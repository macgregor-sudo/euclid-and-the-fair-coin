module

public import FairCoin.Basic

/-!
# Record probabilities and the two counts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin

/-- Postulate 12. True requests yes and false requests no at the indicated pole. -/
def orient (b : Point) (a : Bool) : Point := if a then b else antipode b

/-- Postulate 12. Answer strings may have different poles at every position. -/
theorem prob_orient (μ : Law) (r : List (Point × Bool)) :
    prob μ (r.map (fun t => orient t.1 t.2)) =
      μ (fun x => (r.map (fun t => if t.2 then yes x t.1 else 1 - yes x t.1)).prod) := by
  unfold prob
  congr 1
  funext x
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  cases t with
  | mk b a => cases a <;> simp [orient, yes_antipode]

/-- Postulate 12. Summing over an unrecorded answer deletes that test. -/
theorem prob_split (μ : Law) (b : Point) (bs : List Point) :
    prob μ (b :: bs) + prob μ (antipode b :: bs) = prob μ bs := by
  have hsplit :
      (fun x => ((b :: bs).map (yes x)).prod) +
          (fun x => ((antipode b :: bs).map (yes x)).prod) =
        (fun x => (bs.map (yes x)).prod) := by
    funext x
    simp only [Pi.add_apply, List.map_cons, List.prod_cons, yes_antipode]
    ring
  simpa only [prob, map_add] using congrArg (fun f => μ f) hsplit

/-- Definition 16. The empty product has equal expectation for normalized sources. -/
theorem First.pos {μ ν : Law} {k : ℕ} (h : First μ ν k)
    (h1 : μ (fun _ => 1) = ν (fun _ => 1)) : 0 < k := by
  by_contra! hz
  have hk : k = 0 := by omega
  subst k
  apply h.1
  intro bs hlen
  have hnil : bs = [] := List.length_eq_zero_iff.mp hlen
  subst bs
  simpa only [prob, List.map_nil, List.prod_nil] using h1

/-- Definition 16. Agreement on long records implies agreement on all shorter ones. -/
theorem Agree.mono {μ ν : Law} {m k : ℕ} (h : Agree μ ν k) (hm : m ≤ k) :
    Agree μ ν m := by
  revert h
  induction hm with
  | refl => exact id
  | @step n hmn ih =>
    intro h
    apply ih
    intro bs hlen
    let b : Point := ⟨![1, 0, 0], by norm_num [dot]⟩
    calc
      prob μ bs = prob μ (b :: bs) + prob μ (antipode b :: bs) :=
        (prob_split μ b bs).symm
      _ = prob ν (b :: bs) + prob ν (antipode b :: bs) := by
        rw [h (b :: bs) (by simp [hlen]), h (antipode b :: bs) (by simp [hlen])]
      _ = prob ν bs := prob_split ν b bs

/-- Definition 16. A change by m has a least witness. -/
theorem exists_first_le {μ ν : Law} {m : ℕ} (h : ¬ Agree μ ν m) :
    ∃ k, First μ ν k ∧ k ≤ m := by
  classical
  have hex : ∃ k, ¬ Agree μ ν k := ⟨m, h⟩
  exact ⟨Nat.find hex, Nat.isLeast_find hex, Nat.find_min' hex h⟩

/-- Definition 16. Exclusion detects the first change if all earlier records agree. -/
theorem first_of_exclusion {μ ν : Law} {n : ℕ} (he : Exclusion μ ν n)
    (ha : ∀ k, k < n → Agree μ ν k) : First μ ν n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨bs, hlen, hzero, hpos⟩ := he.1
    intro h
    have heq := h bs hlen
    linarith
  · intro k hk
    by_contra! hkn
    exact hk (ha k hkn)

/-- Proposition 17. The exact excluded set is the list of antipodes. -/
theorem conditional_eq_zero_iff (x : Point) (bs : List Point) :
    (bs.map (yes x)).prod = 0 ↔ x ∈ bs.map antipode := by
  rw [List.prod_eq_zero_iff]
  simp only [List.mem_map, yes_eq_zero_iff, eq_comm]

/-- Every factor in a conditional record probability is nonnegative. -/
private theorem record_nonneg (x : Point) (bs : List Point) :
    0 ≤ (bs.map (yes x)).prod := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact (yes_mem x b).1

/-- Proposition 17. A finite record has positive probability for every
probability measure giving zero mass to each point. -/
theorem prob_pos_of_nullSingleton (μ : Measure Point) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (bs : List Point) : 0 < prob (lawOf μ) bs := by
  rw [prob_lawOf, integral_pos_iff_support_of_nonneg
    (fun x => record_nonneg x bs) (record_integrable μ bs)]
  have hsupport : Function.support (fun x => (bs.map (yes x)).prod) =
      ({x | x ∈ bs.map antipode} : Set Point)ᶜ := by
    ext x
    exact not_congr (conditional_eq_zero_iff x bs)
  have hfinite := (bs.map antipode).finite_toSet
  rw [hsupport, prob_compl_eq_one_sub hfinite.measurableSet, hfinite.measure_zero μ, tsub_zero]
  exact zero_lt_one

section Finite
variable {ι : Type} [Fintype ι]

/-- Proposition 17. Positive weights make a zero probability equivalent to
excluding every point individually. -/
theorem weighted_prob_eq_zero_iff (v : ι → Point) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (bs : List Point) :
    prob (weighted v w) bs = 0 ↔ ∀ i, v i ∈ bs.map antipode := by
  rw [prob, weighted_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i).le (record_nonneg (v i) bs))]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, (hw _).ne', false_or,
    conditional_eq_zero_iff]

/-- The antipodes of the all-no record enumerate the original points. -/
private theorem mem_antipodes_all_no (v : ι → Point) (e : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    v i ∈ (List.ofFn fun j => antipode (v (e j))).map antipode := by
  rw [List.map_ofFn]
  exact List.mem_ofFn.mpr ⟨e.symm i, by simp [Function.comp_apply]⟩

/-- Proposition 17. Testing every point once and recording no always works. -/
theorem all_no_weighted (v : ι → Point) (w : ι → ℝ) (e : Fin (Fintype.card ι) ≃ ι) :
    prob (weighted v w) (List.ofFn fun j => antipode (v (e j))) = 0 := by
  rw [prob, weighted_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [(conditional_eq_zero_iff _ _).mpr (mem_antipodes_all_no v e i), mul_zero]

/-- For exclusion, positive weights suffice regardless of their sum. -/
theorem exclusion_weighted_of_pos (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Law) (hμ : ∀ bs : List Point, 0 < prob μ bs) :
    Exclusion (weighted v w) μ (Fintype.card ι) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let bs := List.ofFn fun j => antipode (v (e j))
  refine ⟨⟨bs, List.length_ofFn, all_no_weighted v w e, hμ bs⟩, ?_⟩
  rintro n ⟨cs, rfl, hz, _⟩
  have hcovered := (weighted_prob_eq_zero_iff v w hw cs).mp hz
  have hsub : Finset.univ.image v ⊆ (cs.map antipode).toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hcovered i)
  calc
    Fintype.card ι = (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ]
    _ ≤ (cs.map antipode).toFinset.card := Finset.card_le_card hsub
    _ ≤ cs.length := by simpa using (cs.map antipode).toFinset_card_le

set_option linter.unusedVariables false in
/-- Proposition 17. Distinct points of positive weight require one test apiece. -/
theorem exclusion_weighted (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (μ : Law) (hμ : ∀ bs : List Point, 0 < prob μ bs) :
    Exclusion (weighted v w) μ (Fintype.card ι) := by
  exact exclusion_weighted_of_pos v hv w hw μ hμ

/-- Proposition 17 for equal weights, including the great-circle case. -/
theorem exclusion_uniform [Nonempty ι] (v : ι → Point) (hv : Function.Injective v)
    (μ : Law) (hμ : ∀ bs : List Point, 0 < prob μ bs) :
    Exclusion (uniform v) μ (Fintype.card ι) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact exclusion_weighted_of_pos v hv _ (fun _ => inv_pos.mpr hcard) μ hμ

/-- Lemma 20. The strict inequality holds for any greatest weight, including ties. -/
theorem greatest_weight (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hn : 3 ≤ Fintype.card ι) (i : ι) (hi : ∀ j, w j ≤ w i) :
    1 / (Fintype.card ι : ℝ) ≤ w i ∧
      w i < q (weighted v w) (v i) (Fintype.card ι - 1) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  constructor
  · apply (div_le_iff₀ hcard).2
    calc
      1 = ∑ j, w j := hw1.symm
      _ ≤ ∑ _j : ι, w i := Finset.sum_le_sum fun j _ => hi j
      _ = w i * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  · classical
    let s : Finset ι := Finset.univ.erase i
    have hs : 1 < s.card := by
      dsimp [s]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    have hsome : ∃ j ∈ s, 0 < yes (v j) (v i) := by
      obtain ⟨j, hj, _⟩ := Finset.exists_mem_ne hs i
      by_cases hz : yes (v j) (v i) = 0
      · obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne hs j
        refine ⟨k, hk, lt_of_le_of_ne (yes_mem (v k) (v i)).1 ?_⟩
        intro he
        exact hkj (hv ((yes_eq_zero_iff _ _).mp he.symm |>.trans
          ((yes_eq_zero_iff _ _).mp hz).symm))
      · exact ⟨j, hj, lt_of_le_of_ne (yes_mem (v j) (v i)).1 (Ne.symm hz)⟩
    let term (j : ι) := w j * yes (v j) (v i) ^ (Fintype.card ι - 1)
    have hsum : 0 < ∑ j ∈ s, term j := by
      apply Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (pow_nonneg (yes_mem _ _).1 _))
      obtain ⟨j, hj, hp⟩ := hsome
      exact ⟨j, hj, mul_pos (hw j) (pow_pos hp _)⟩
    have hself : term i = w i := by simp [term]
    have hadd := Finset.sum_erase_add Finset.univ term (Finset.mem_univ i)
    change (∑ j ∈ s, term j) + term i = ∑ j, term j at hadd
    rw [q, weighted_apply]
    change w i < ∑ j, term j
    rw [← hadd, hself]
    linarith

/-- Theorem 21, sphere clause. For area, Corollary 15 supplies hq,
and Proposition 17 supplies hμ. -/
theorem sphere_comparison (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hn : 3 ≤ Fintype.card ι) (μ : Law) (h1 : μ (fun _ => 1) = 1)
    (hμ : ∀ bs : List Point, 0 < prob μ bs)
    (hq : ∀ b, q μ b (Fintype.card ι - 1) = 1 / (Fintype.card ι : ℝ)) :
    (∃ d, First (weighted v w) μ d ∧ 0 < d ∧ d ≤ Fintype.card ι - 1) ∧
    Fintype.card ι - 1 < Fintype.card ι ∧
    Exclusion (weighted v w) μ (Fintype.card ι) := by
  have hnonempty : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w hnonempty
  have hiq := greatest_weight v hv w hw hw1 hn i (fun j => hi j (Finset.mem_univ j))
  have hd : ¬ Agree (weighted v w) μ (Fintype.card ι - 1) := by
    intro ha
    have heq := ha (List.replicate (Fintype.card ι - 1) (v i)) (List.length_replicate ..)
    rw [prob_replicate, prob_replicate, hq] at heq
    linarith [hiq.1, hiq.2]
  obtain ⟨d, hd, hle⟩ := exists_first_le hd
  have hmass : weighted v w (fun _ => 1) = μ (fun _ => 1) := by
    simp only [weighted_apply, mul_one, hw1, h1]
  exact ⟨⟨d, hd, hd.pos hmass, hle⟩, by omega, exclusion_weighted v hv w hw hw1 μ hμ⟩
end Finite

/-- Proposition 18, also used in Corollary 27. A product may mix
conditional chances with signed heights, in any directions. -/
theorem Agree.mixed {μ ν : Law} {k : ℕ} (h : Agree μ ν k)
    (bs cs : List Point) (hlen : bs.length + cs.length ≤ k) :
    μ (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod) =
    ν (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod) := by
  induction cs generalizing bs with
  | nil =>
    have hlen' : bs.length ≤ k := by simpa using hlen
    simpa only [prob, List.map_nil, List.prod_nil, mul_one] using h.mono hlen' bs rfl
  | cons c cs ih =>
    have hbase := ih bs (by simp only [List.length_cons] at hlen; omega)
    have hhead := ih (c :: bs) (by simp only [List.length_cons] at hlen ⊢; omega)
    have hexpand :
        (fun x => (bs.map (yes x)).prod * ((c :: cs).map (height x)).prod) =
          (2 : ℝ) • (fun x => ((c :: bs).map (yes x)).prod * (cs.map (height x)).prod) -
            (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod) := by
      funext x
      simp only [List.map_cons, List.prod_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hc : height x c = 2 * yes x c - 1 := by unfold yes; ring
      rw [hc]
      ring
    simp only [hexpand, map_sub, map_smul, hbase, hhead]

/-- Products of heights also determine every mixed product with the same degree bound. -/
private theorem agree_mixed_of_heights {μ ν : Law} {k : ℕ}
    (h : ∀ cs : List Point, cs.length ≤ k →
      μ (fun x => (cs.map (height x)).prod) = ν (fun x => (cs.map (height x)).prod))
    (bs cs : List Point) (hlen : bs.length + cs.length ≤ k) :
    μ (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod) =
    ν (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod) := by
  induction bs generalizing cs with
  | nil =>
    have hlen' : cs.length ≤ k := by simpa using hlen
    simpa only [List.map_nil, List.prod_nil, one_mul] using h cs hlen'
  | cons b bs ih =>
    have hbase := ih cs (by simp only [List.length_cons] at hlen; omega)
    have hhead := ih (b :: cs) (by simp only [List.length_cons] at hlen ⊢; omega)
    have hexpand :
        (fun x => ((b :: bs).map (yes x)).prod * (cs.map (height x)).prod) =
          (1 / 2 : ℝ) • ((fun x => (bs.map (yes x)).prod * ((b :: cs).map (height x)).prod) +
            (fun x => (bs.map (yes x)).prod * (cs.map (height x)).prod)) := by
      funext x
      simp only [List.map_cons, List.prod_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yes]
      ring
    simp only [hexpand, map_add, map_smul, hbase, hhead]

/-- Proposition 18. All poles and repetitions are allowed, including an
empty product for the degree-zero equality of masses. -/
theorem agree_iff_heights (μ ν : Law) (k : ℕ) :
    Agree μ ν k ↔ ∀ bs : List Point, bs.length ≤ k →
      μ (fun x => (bs.map (height x)).prod) = ν (fun x => (bs.map (height x)).prod) := by
  constructor
  · intro h bs hlen
    simpa only [List.map_nil, List.prod_nil, one_mul] using h.mixed [] bs (by simpa)
  · intro h bs hlen
    simpa only [prob, List.map_nil, List.prod_nil, mul_one] using
      agree_mixed_of_heights h bs [] (by simp [hlen])

end FairCoin
