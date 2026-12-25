module

public import FairCoin.Records

/-!
# Signs, sums of squares and the one-vertex criterion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix

namespace FairCoin

/-- Construction 24. Three mutually perpendicular unit radii. -/
def Perpendicular (e : Fin 3 → Point) : Prop :=
  ∀ i j, i ≠ j → height (e i) (e j) = 0

/-- Construction 24. An unused copy contributes 1 to the product. -/
def scoreCoord (e : Fin 3 → Point) (x : Point) : Option (Fin 3) → ℝ
  | none => 1
  | some i => height x (e i)

/-- Construction 24. At a skipped slot the only possible sign is +1.
True is the positive sign, false the negative sign. -/
def signChance (e : Fin 3 → Point) (x : Point) : Option (Fin 3) → Bool → ℝ
  | none, a => if a then 1 else 0
  | some i, a => if a then yes x (e i) else 1 - yes x (e i)

/-- Construction 24. Count the minus signs in a list of signs, one for each copy. -/
def noCount {k : ℕ} (a : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun j => a j = false).card

/-- Construction 24. The mean score of an ordered list at the point x, a product of coordinates. -/
def score {k : ℕ} (e : Fin 3 → Point) (I : Fin k → Option (Fin 3)) (x : Point) : ℝ :=
  ∏ j, scoreCoord e x (I j)

/-- Construction 24. With independent answers conditional on x, the
mean sign is the product of the selected coordinates. -/
theorem mean_score {k : ℕ} (e : Fin 3 → Point) (I : Fin k → Option (Fin 3)) (x : Point) :
    (∑ a : Fin k → Bool, (-1 : ℝ) ^ noCount a * ∏ j, signChance e x (I j) (a j)) =
      score e I x := by
  let sign : Bool → ℝ := fun b => if b = false then -1 else 1
  have hsign (a : Fin k → Bool) : (-1 : ℝ) ^ noCount a = ∏ j, sign (a j) := by
    simp only [sign, noCount, ← Finset.prod_filter, Finset.prod_const]
  have hslot (j : Fin k) :
      (∑ b : Bool, sign b * signChance e x (I j) b) = scoreCoord e x (I j) := by
    rw [Fintype.sum_bool]
    cases I j with
    | none => simp [sign, signChance, scoreCoord]
    | some i => simp [sign, signChance, scoreCoord, yes]; ring
  simp only [hsign, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool)
    (fun j b => sign b * signChance e x (I j) b)]
  simp only [hslot, score]

/-- Lemma 25. The decomposition of signed height in any three perpendicular axes. -/
theorem height_axes (e : Fin 3 → Point) (he : Perpendicular e) (x y : Point) :
    (∑ i, height x (e i) * height y (e i)) = height x y := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (e i).val j
  have hrows : E * Eᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ a, (e i).val a * (e j).val a) = if i = j then 1 else 0
    rw [Fin.sum_univ_three]
    change height (e i) (e j) = if i = j then 1 else 0
    by_cases h : i = j
    · subst j
      simp
    · simpa [h] using he i j h
  have hcols : Eᵀ * E = 1 := mul_eq_one_comm.mp hrows
  have hmul (z : Point) : E *ᵥ z.val = fun i => height z (e i) := by
    funext i
    rw [Matrix.mulVec, dotProduct_comm]
    simp only [dotProduct, Fin.sum_univ_three, E, height, dot]
  have htranspose (z : Point) : z.val ᵥ* Eᵀ = E *ᵥ z.val := by
    funext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct_comm, Matrix.transpose_apply]
  change (fun i => height x (e i)) ⬝ᵥ (fun i => height y (e i)) = height x y
  rw [← hmul x, ← hmul y, ← htranspose x, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hcols, Matrix.one_mulVec]
  simp only [dotProduct, Fin.sum_univ_three, height, dot]

/-- Lemma 25. In the second product, each pole can be chosen independently. -/
theorem mixed_kernel {k : ℕ} (e : Fin 3 → Point) (he : Perpendicular e)
    (x : Point) (bs : Fin k → Point) :
    (∑ I : Fin k → Option (Fin 3),
      score e I x * ∏ j, scoreCoord e (bs j) (I j)) =
      (2 : ℝ) ^ k * (∏ j, yes x (bs j)) := by
  classical
  have hslot (b : Point) :
      (∑ i : Option (Fin 3), scoreCoord e x i * scoreCoord e b i) = 2 * yes x b := by
    rw [Fintype.sum_option]
    simp only [scoreCoord, one_mul, height_axes e he, yes]
    ring
  simp only [score, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Option (Fin 3))
    (fun j i => scoreCoord e x i * scoreCoord e (bs j) i)]
  simp only [hslot, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Lemma 25. Both forms of the sum over the full set of ordered lists. -/
theorem score_kernel (e : Fin 3 → Point) (he : Perpendicular e) (x y : Point) (k : ℕ) :
    (∑ I : Fin k → Option (Fin 3), score e I x * score e I y) =
      (1 + height x y) ^ k ∧
    (1 + height x y) ^ k = (2 : ℝ) ^ k * yes x y ^ k := by
  have hscale : 1 + height x y = 2 * yes x y := by unfold yes; ring
  have hpower : (1 + height x y) ^ k = (2 : ℝ) ^ k * yes x y ^ k := by
    rw [hscale, mul_pow]
  refine ⟨?_, hpower⟩
  rw [hpower]
  simpa [score, Finset.prod_const] using mixed_kernel (k := k) e he x (fun _ => y)

section Vertices
variable {ι : Type} [Fintype ι]

/-- Definition 23. A permutation preserving all heights preserves the
all-yes probability upon moving the pole. -/
theorem q_at_vertex (v : ι → Point) (hv : Homogeneous v) (i j : ι) (k : ℕ) :
    q (uniform v) (v i) k = q (uniform v) (v j) k := by
  obtain ⟨σ, hσ, hp⟩ := hv i j
  simp only [q, uniform_apply]
  congr 1
  calc
    (∑ a, yes (v a) (v i) ^ k) = ∑ a, yes (v (σ a)) (v (σ i)) ^ k := by
      simp only [yes, hp]
    _ = ∑ a, yes (v a) (v j) ^ k := by
      rw [hσ]
      exact Equiv.sum_comp σ (fun a => yes (v a) (v j) ^ k)

/-- Linearity carries a finite scalar-weighted sum out of an expectation. -/
private theorem law_sum_mul {α : Type} [Fintype α] (ν : Law)
    (a : α → ℝ) (f : α → Point → ℝ) :
    ν (fun x => ∑ j, a j * f j x) = ∑ j, a j * ν (f j) := by
  have hf : (fun x => ∑ j, a j * f j x) = ∑ j, a j • f j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The uniform average of a constant on an inhabited vertex set is that constant. -/
private theorem uniform_const (v : ι → Point) (i : ι) (c : ℝ) : uniform v (fun _ => c) = c := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniform_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard

/-- The probability of an indexed record is the mean of the corresponding finite product. -/
private theorem prob_ofFn (ν : Law) {k : ℕ} (bs : Fin k → Point) :
    prob ν (List.ofFn bs) = ν (fun x => ∏ j, yes x (bs j)) := by
  unfold prob
  congr 1
  funext x
  simp only [List.map_ofFn, Fin.prod_ofFn, Function.comp_apply]

/-- The coordinate directions give three unit radii. -/
private def coordinateAxes (i : Fin 3) : Point :=
  ⟨fun j => if i = j then 1 else 0, by fin_cases i <;> norm_num [dot]⟩

/-- Distinct coordinate radii are perpendicular. -/
private theorem coordinateAxes_perp : Perpendicular coordinateAxes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [coordinateAxes, height, dot]

/-- Lemma 25. The excess at a vertex is the sum of the squared mean
differences for all four choices per copy, divided by two to the kth power. -/
theorem vertex_sum_squares (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (μ : Law) (k : ℕ) (h1 : μ (fun _ => 1) = 1)
    (hq : ∀ b, q μ b k = 1 / ((k : ℝ) + 1)) (e : Fin 3 → Point) (he : Perpendicular e) :
    q (uniform v) (v i) k - 1 / ((k : ℝ) + 1) =
      (1 / (2 : ℝ) ^ k) *
        ∑ I : Fin k → Option (Fin 3), ((uniform v - μ) (score e I)) ^ 2 := by
  let Δ : Law := uniform v - μ
  let c : ℝ := 1 / ((k : ℝ) + 1)
  have hinner (y : Point) :
      (∑ I : Fin k → Option (Fin 3), Δ (score e I) * score e I y) =
        (2 : ℝ) ^ k * (q (uniform v) y k - c) := by
    simp only [mul_comm (Δ _) (score _ _ _)]
    rw [← law_sum_mul Δ (fun I => score e I y) (score e)]
    have hf : (fun x => ∑ I : Fin k → Option (Fin 3), score e I y * score e I x) =
        (2 : ℝ) ^ k • (fun x => yes x y ^ k) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(score_kernel e he y x k).1, (score_kernel e he y x k).2, yes_comm y x]
    rw [hf, map_smul]
    change (2 : ℝ) ^ k * (q (uniform v) y k - q μ y k) = _
    rw [hq]
  have henergy :
      (∑ I : Fin k → Option (Fin 3), (Δ (score e I)) ^ 2) =
        (2 : ℝ) ^ k * Δ (fun y => q (uniform v) y k - c) := calc
    _ = Δ (fun y => ∑ I : Fin k → Option (Fin 3), Δ (score e I) * score e I y) := by
      rw [law_sum_mul]
      simp only [pow_two]
    _ = _ := by
      rw [show (fun y => ∑ I : Fin k → Option (Fin 3), Δ (score e I) * score e I y) =
        (2 : ℝ) ^ k • (fun y => q (uniform v) y k - c) from funext hinner,
        map_smul, smul_eq_mul]
  have hfinite : uniform v (fun y => q (uniform v) y k) = q (uniform v) (v i) k := by
    rw [uniform_apply]
    simp only [q_at_vertex v hv _ i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      have : Nonempty ι := ⟨i⟩
      exact_mod_cast Fintype.card_ne_zero
    exact mul_div_cancel_left₀ _ hcard
  have hreference : μ (fun y => q (uniform v) y k) = c := by
    have hf : (fun y => q (uniform v) y k) =
        fun y => ∑ j, (Fintype.card ι : ℝ)⁻¹ * yes y (v j) ^ k := by
      funext y
      simp only [q, uniform, weighted_apply, yes_comm _ y]
    rw [hf, law_sum_mul]
    change (∑ j, (Fintype.card ι : ℝ)⁻¹ * q μ (v j) k) = c
    simp only [hq]
    rw [← weighted_apply v (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => c)]
    exact uniform_const v i c
  have hconst : Δ (fun _ => c) = 0 := by
    have hf : (fun _ : Point => c) = c • (fun _ : Point => (1 : ℝ)) := by
      funext x
      simp
    rw [hf, map_smul]
    simp only [Δ, LinearMap.sub_apply, uniform_const v i, h1, sub_self, smul_zero]
  have hdiff : Δ (fun y => q (uniform v) y k - c) = q (uniform v) (v i) k - c := by
    rw [show (fun y => q (uniform v) y k - c) =
      (fun y => q (uniform v) y k) - (fun _ => c) from rfl, map_sub, hconst, sub_zero]
    change uniform v (fun y => q (uniform v) y k) - μ (fun y => q (uniform v) y k) = _
    rw [hfinite, hreference]
  change q (uniform v) (v i) k - c =
    (1 / (2 : ℝ) ^ k) * ∑ I : Fin k → Option (Fin 3), (Δ (score e I)) ^ 2
  rw [henergy, hdiff]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpow, one_mul]

/-- Theorem 26. The pole can be any one vertex. Agreement is for every
record of length k, including records with different test directions. -/
theorem one_vertex (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (μ : Law) (k : ℕ) (h1 : μ (fun _ => 1) = 1)
    (hq : ∀ b, q μ b k = 1 / ((k : ℝ) + 1)) :
    Agree (uniform v) μ k ↔ q (uniform v) (v i) k = 1 / ((k : ℝ) + 1) := by
  constructor
  · intro ha
    simpa only [prob_replicate, hq] using ha (List.replicate k (v i)) (List.length_replicate ..)
  · intro hvertex bs hlen
    let Δ : Law := uniform v - μ
    have hsquares := vertex_sum_squares v hv i μ k h1 hq coordinateAxes coordinateAxes_perp
    rw [hvertex, sub_self] at hsquares
    have hsum : (∑ I : Fin k → Option (Fin 3), (Δ (score coordinateAxes I)) ^ 2) = 0 :=
      (mul_eq_zero.mp hsquares.symm).resolve_left (by positivity)
    have hscore (I : Fin k → Option (Fin 3)) : Δ (score coordinateAxes I) = 0 := by
      apply sq_eq_zero_iff.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun J _ => sq_nonneg (Δ (score coordinateAxes J)))).mp
        hsum I (Finset.mem_univ I)
    let poles : Fin k → Point := fun j => bs.get (Fin.cast hlen.symm j)
    have hrebuild : List.ofFn poles = bs := by
      subst k
      exact List.ofFn_get bs
    have hf : (fun x => ∑ I : Fin k → Option (Fin 3),
        (∏ j, scoreCoord coordinateAxes (poles j) (I j)) * score coordinateAxes I x) =
          (2 : ℝ) ^ k • (fun x => ∏ j, yes x (poles j)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      simpa only [mul_comm (∏ j, _)] using mixed_kernel coordinateAxes coordinateAxes_perp x poles
    have hrecord : Δ (fun x => ∏ j, yes x (poles j)) = 0 := by
      have hh := congrArg Δ hf
      simp only [law_sum_mul, hscore, mul_zero, Finset.sum_const_zero, map_smul, smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
    rw [← hrebuild, prob_ofFn, prob_ofFn]
    exact sub_eq_zero.mp hrecord

/-- Theorem 26. Whenever some record differs, the all-yes record at
any vertex is strictly more probable under the finite source. -/
theorem one_vertex_gt (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (μ : Law) (k : ℕ) (h1 : μ (fun _ => 1) = 1)
    (hq : ∀ b, q μ b k = 1 / ((k : ℝ) + 1)) (hd : ¬ Agree (uniform v) μ k) :
    1 / ((k : ℝ) + 1) < q (uniform v) (v i) k := by
  have hsquares := vertex_sum_squares v hv i μ k h1 hq coordinateAxes coordinateAxes_perp
  have hnonneg : 0 ≤ q (uniform v) (v i) k - 1 / ((k : ℝ) + 1) := by
    rw [hsquares]
    positivity
  have hne : q (uniform v) (v i) k ≠ 1 / ((k : ℝ) + 1) :=
    fun h => hd ((one_vertex v hv i μ k h1 hq).mpr h)
  exact lt_of_le_of_ne (sub_nonneg.mp hnonneg) (Ne.symm hne)

/-- Corollary 27. Every record of tests at one vertex is included. False counts
as a no. Each reversal negates the same positive excess. -/
theorem first_parity (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (μ : Law) (k : ℕ) (h1 : μ (fun _ => 1) = 1)
    (hq : ∀ b, q μ b k = 1 / ((k : ℝ) + 1)) (hd : First (uniform v) μ k) :
    let b := v i
    let gap := q (uniform v) b k - 1 / ((k : ℝ) + 1)
    0 < gap ∧ gap = (1 / (2 : ℝ) ^ k) * (uniform v - μ) (fun x => height x b ^ k) ∧
    ∀ r : List Bool, r.length = k →
      let bs := r.map (fun a => if a then b else antipode b)
      prob (uniform v) bs - prob μ bs = (-1 : ℝ) ^ r.count false * gap := by
  dsimp only
  let b := v i
  let Δ : Law := uniform v - μ
  have hshort (n : ℕ) (hn : n < k) : Agree (uniform v) μ n := by
    by_contra h
    exact (Nat.not_le_of_lt hn) (hd.2 h)
  have hscaled (r : List Bool) (t : ℕ) (hlen : r.length + t = k) :
      (2 : ℝ) ^ r.length *
          Δ (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ t) =
        (-1 : ℝ) ^ r.count false * Δ (fun x => height x b ^ k) := by
    induction r generalizing t with
    | nil =>
      simp only [List.length_nil, zero_add] at hlen
      simp [hlen]
    | cons a r ih =>
      have hz : Δ (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ t) = 0 := by
        have hn : r.length + t < k := by simp only [List.length_cons] at hlen; omega
        have h := (hshort _ hn).mixed (r.map (orient b)) (List.replicate t b) (by simp)
        simpa only [Δ, LinearMap.sub_apply, List.map_replicate, List.prod_replicate,
          sub_eq_zero] using h
      let s : ℝ := if a then 1 else -1
      have hf : (2 : ℝ) •
          (fun x => (((a :: r).map (orient b)).map (yes x)).prod * height x b ^ t) =
          (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ t) +
            s • (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ (t + 1)) := by
        funext x
        cases a <;> simp [s, orient, yes, pow_succ] <;> ring
      have hstep :
          2 * Δ (fun x => (((a :: r).map (orient b)).map (yes x)).prod * height x b ^ t) =
            s * Δ (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ (t + 1)) := by
        simpa only [map_add, map_smul, smul_eq_mul, hz, zero_add] using congrArg Δ hf
      calc
        _ = (2 : ℝ) ^ r.length *
            (2 * Δ (fun x => (((a :: r).map (orient b)).map (yes x)).prod * height x b ^ t)) := by
          rw [List.length_cons, pow_succ, mul_assoc]
        _ = s * ((2 : ℝ) ^ r.length *
            Δ (fun x => ((r.map (orient b)).map (yes x)).prod * height x b ^ (t + 1))) := by
          rw [hstep]
          ring
        _ = _ := by
          rw [ih (t + 1) (by simp only [List.length_cons] at hlen; omega)]
          cases a <;> simp [s, pow_succ]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hsigned (r : List Bool) (hr : r.length = k) :
      prob (uniform v) (r.map (orient b)) - prob μ (r.map (orient b)) =
        (-1 : ℝ) ^ r.count false * ((1 / (2 : ℝ) ^ k) * Δ (fun x => height x b ^ k)) := by
    have h := hscaled r 0 (by simpa using hr)
    simp only [pow_zero, mul_one, hr] at h
    unfold prob
    change Δ (fun x => ((r.map (orient b)).map (yes x)).prod) = _
    apply (mul_left_cancel₀ hpow)
    rw [h]
    field_simp
  have hall : q (uniform v) b k - 1 / ((k : ℝ) + 1) =
      (1 / (2 : ℝ) ^ k) * Δ (fun x => height x b ^ k) := by
    simpa [orient, prob_replicate, hq, b, List.count_replicate] using
      hsigned (List.replicate k true) (List.length_replicate ..)
  refine ⟨sub_pos.mpr (one_vertex_gt v hv i μ k h1 hq hd.1), hall, ?_⟩
  intro r hr
  rw [hall]
  exact hsigned r hr

end Vertices

end FairCoin
