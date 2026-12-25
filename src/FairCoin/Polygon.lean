module

public import FairCoin.Records

/-!
# Great circles and regular polygons
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real

namespace FairCoin

namespace GreatCircle

/-- The equator supplies a concrete marked circle for the existence check. -/
def equator : GreatCircle where
  u := ⟨![1, 0, 0], by norm_num [dot]⟩
  v := ⟨![0, 1, 0], by norm_num [dot]⟩
  perp := by norm_num [height, dot]

/-- Definition 16. Angular parametrization is continuous. -/
theorem continuous_point (C : GreatCircle) : Continuous C.point := by
  exact (continuous_cos.smul continuous_const |>.add
    (continuous_sin.smul continuous_const)).subtype_mk _

/-- Lemma 19. Tests may point outside the plane of the circle. -/
theorem height_point (C : GreatCircle) (θ : ℝ) (b : Point) :
    height (C.point θ) b = cos θ * height C.u b + sin θ * height C.v b := by
  simp only [height, dot, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Lemma 19. The relative angle determines the height between points of the circle. -/
theorem height_point_point (C : GreatCircle) (θ φ : ℝ) :
    height (C.point θ) (C.point φ) = cos (θ - φ) := by
  have hvu : height C.v C.u = 0 := (height_comm _ _).trans C.perp
  rw [height_point, height_comm C.u, height_comm C.v, height_point, height_point,
    height_self, height_self, C.perp, hvu, cos_sub]
  ring

/-- Lemma 19. Two angles less than one turn apart cannot yield the same point. -/
theorem point_inj_of_sub (C : GreatCircle) {θ φ : ℝ}
    (h₁ : -(2 * π) < θ - φ) (h₂ : θ - φ < 2 * π) (heq : C.point θ = C.point φ) :
    θ = φ := by
  have hcos : cos (θ - φ) = 1 := by
    rw [← height_point_point C, heq, height_self]
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp hcos)

/-- Definition 16. A half-open turn has no repeated points. -/
theorem point_injOn (C : GreatCircle) (a : ℝ) :
    Set.InjOn C.point (Set.Ioc a (a + 2 * π)) := by
  intro θ hθ φ hφ heq
  apply C.point_inj_of_sub _ _ heq
  · linarith [hθ.1, hφ.2]
  · linarith [hφ.1, hθ.2]

/-- Theorem 21. The finite equal-weight source has n distinct points. -/
theorem vertex_injective (C : GreatCircle) (n : ℕ) (α : ℝ) :
    Function.Injective (C.vertex n α) := by
  intro i j hij
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hstep : 0 < 2 * π / (n : ℝ) := by positivity
  have hangle (k : Fin n) : angle n α k ∈ Set.Ico α (α + 2 * π) := by
    have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
    have he : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    unfold angle
    linarith [mul_lt_mul_of_pos_right hk hstep]
  have he := C.point_inj_of_sub
    (show -(2 * π) < angle n α i - angle n α j by linarith [(hangle i).1, (hangle j).2])
    (show angle n α i - angle n α j < 2 * π by linarith [(hangle i).2, (hangle j).1])
    hij
  apply Fin.ext
  have hval : (i.val : ℝ) = j.val :=
    (mul_left_inj' hstep.ne').mp (add_left_cancel he)
  exact_mod_cast hval

/-- Definition 16. The normalized pushforward has total mass one. -/
instance arcMeasure_probability (C : GreatCircle) : IsProbabilityMeasure C.arcMeasure := by
  refine ⟨?_⟩
  rw [arcMeasure, smul_apply, Measure.map_apply C.continuous_point.measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * π)⁻¹),
    inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), ENNReal.ofReal_one]

/-- Proposition 17. Every singleton has arc length zero. -/
instance arcMeasure_nullSingleton (C : GreatCircle) : NullSingletonClass C.arcMeasure := by
  constructor
  intro x
  have hm := C.continuous_point.measurable
  rw [arcMeasure, smul_apply, Measure.map_apply hm (measurableSet_singleton x),
    Measure.restrict_apply ((measurableSet_singleton x).preimage hm)]
  have hs : (C.point ⁻¹' {x} ∩ Set.Ioc (0 : ℝ) (2 * π)).Subsingleton := by
    intro θ hθ φ hφ
    apply C.point_injOn 0 (by simpa using hθ.2) (by simpa using hφ.2)
    exact (Set.mem_singleton_iff.mp hθ.1).trans (Set.mem_singleton_iff.mp hφ.1).symm
  rw [hs.measure_zero volume, smul_eq_mul, mul_zero]

/-- Definition 16. This integral formula gives the mean of every continuous function. -/
theorem arc_apply (C : GreatCircle) (f : Point → ℝ) (hf : Continuous f) :
    C.arc f = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f (C.point θ) := by
  have hp := C.continuous_point.measurable.aemeasurable
    (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))
  have hi := ((hf.comp C.continuous_point).intervalIntegrable
    (μ := volume) 0 (2 * π)).1
  have hm := (integrable_map_measure hf.aestronglyMeasurable hp).2 hi
  rw [arc, arcMeasure, lawOf_apply _ _ (hm.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map hp hf.aestronglyMeasurable, intervalIntegral.integral_of_le (by positivity)]

/-- Proposition 17. The great-circle source admits every finite record. -/
theorem arc_prob_pos (C : GreatCircle) (bs : List Point) : 0 < prob C.arc bs := by
  exact prob_pos_of_nullSingleton C.arcMeasure bs

/-- Lemma 19. Angular expectations on one full turn. -/
def turn : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (2 * π)⁻¹ • lawOf (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))

/-- Definition 16. Continuous functions of the angle are integrated over one complete turn. -/
theorem turn_apply (f : ℝ → ℝ) (hf : Continuous f) :
    turn f = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  have hi := (hf.intervalIntegrable (μ := volume) 0 (2 * π)).1
  change (2 * π)⁻¹ * lawOf _ f = _
  rw [lawOf_apply _ _ hi, intervalIntegral.integral_of_le (by positivity)]

/-- Lemma 19. Angular expectations on the n prescribed samples. -/
def sample (n : ℕ) (α : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, LinearMap.proj (angle n α i)

private theorem sample_apply (n : ℕ) (α : ℝ) (f : ℝ → ℝ) :
    sample n α f = (n : ℝ)⁻¹ * ∑ i : Fin n, f (angle n α i) := by
  simp [sample, LinearMap.sum_apply]

private theorem sample_const (n : ℕ) (α : ℝ) (hn : 0 < n) (c : ℝ) :
    sample n α (fun _ => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sample_apply]
  simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn']

private theorem turn_const (c : ℝ) : turn (fun _ => c) = c := by
  rw [turn_apply _ continuous_const, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]

/-- Lemma 19. Pulling back continuous functions to the angular parameter preserves the mean. -/
theorem arc_eq_turn (C : GreatCircle) (f : Point → ℝ) (hf : Continuous f) :
    C.arc f = turn (fun θ => f (C.point θ)) := by
  rw [C.arc_apply f hf]
  exact (turn_apply _ (hf.comp C.continuous_point)).symm

/-- Lemma 19. Pulling back a function along the parametrization of the vertices. -/
theorem uniform_eq_sample (C : GreatCircle) (n : ℕ) (α : ℝ) (f : Point → ℝ) :
    uniform (C.vertex n α) f = sample n α (fun θ => f (C.point θ)) := by
  rw [uniform_apply, sample_apply, Fintype.card_fin, div_eq_inv_mul]
  rfl

/-- Lemma 19. One real cosine with arbitrary phase suffices for both projections. -/
def mode (m : ℤ) (γ : ℝ) (θ : ℝ) : ℝ := cos ((m : ℝ) * θ + γ)

/-- Lemma 19. Nonconstant integral frequencies have mean zero around the circle. -/
theorem turn_mode (m : ℤ) (hm : m ≠ 0) (γ : ℝ) : turn (mode m γ) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [turn_apply _ (by unfold mode; fun_prop)]
  change (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), cos ((m : ℝ) * θ + γ)) = 0
  rw [intervalIntegral.integral_comp_mul_add cos hm', integral_cos, mul_zero, zero_add,
    add_comm ((m : ℝ) * (2 * π)), sin_add_int_mul_two_pi, sub_self, smul_zero, mul_zero]

/-- Lemma 19. A nonzero frequency below n cancels even if its steps repeat. -/
theorem sample_mode (n : ℕ) (α : ℝ) (m : ℤ) (hm : m ≠ 0) (h : m.natAbs < n) (γ : ℝ) :
    sample n α (mode m γ) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hlo : -(n : ℝ) < (m : ℝ) := by
    exact_mod_cast (show -(n : ℤ) < m by omega)
  have hhi : (m : ℝ) < n := by exact_mod_cast (show m < (n : ℤ) by omega)
  let δ := (m : ℝ) * π / n
  have hd₁ : -π < δ := by
    apply (lt_div_iff₀ hn).2
    linarith [mul_lt_mul_of_pos_right hlo pi_pos]
  have hd₂ : δ < π := by
    apply (div_lt_iff₀ hn).2
    linarith [mul_lt_mul_of_pos_right hhi pi_pos]
  have hs : sin δ ≠ 0 :=
    fun hsin => (div_ne_zero (mul_ne_zero hm' pi_ne_zero) hn.ne')
      ((sin_eq_zero_iff_of_lt_of_lt hd₁ hd₂).mp hsin)
  let t (j : ℕ) := (m : ℝ) * α + 2 * (j : ℝ) * δ + γ
  let s (j : ℕ) := sin (t j - δ)
  have hangle (i : Fin n) : mode m γ (angle n α i) = cos (t i.val) := by
    unfold mode angle t δ
    ring_nf
  have hstep (j : ℕ) : 2 * sin δ * cos (t j) = s (j + 1) - s j := by
    have ha : t (j + 1) - δ = t j + δ := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [show s (j + 1) = sin (t (j + 1) - δ) from rfl, ha]
    change _ = sin (t j + δ) - sin (t j - δ)
    rw [sin_sub_sin]
    ring_nf
  have hwrap : s n = s 0 := by
    have he : t n - δ = t 0 - δ + (m : ℝ) * (2 * π) := by
      simp only [t, δ, Nat.cast_zero]
      field_simp
      ring
    exact (congrArg sin he).trans (sin_add_int_mul_two_pi _ m)
  have hsum : 2 * sin δ * (∑ i : Fin n, mode m γ (angle n α i)) = 0 := by
    simp only [hangle]
    rw [Fin.sum_univ_eq_sum_range (fun j => cos (t j)), Finset.mul_sum]
    simp only [hstep, Finset.sum_range_sub, hwrap, sub_self]
  rw [sample_apply, (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero (by norm_num) hs),
    mul_zero]

/-- The two terms are the sum and difference of the two input phases. -/
private theorem cosine_product (a b : ℝ) :
    cos a * cos b = (cos (a + b) + cos (a - b)) / 2 := by
  rw [cos_add, cos_sub]
  ring

/-- Lemma 19. Multiplying by a height shifts a frequency by one in either direction. -/
theorem mode_heights (C : GreatCircle) (n : ℕ) (α : ℝ) (bs : List Point)
    (m : ℤ) (γ : ℝ) (h : m.natAbs + bs.length < n) :
    sample n α (fun θ => mode m γ θ * (bs.map (height (C.point θ))).prod) =
      turn (fun θ => mode m γ θ * (bs.map (height (C.point θ))).prod) := by
  induction bs generalizing m γ with
  | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one]
      by_cases hm : m = 0
      · subst m
        simpa [mode] using (sample_const n α (by simpa using h) (cos γ)).trans
          (turn_const (cos γ)).symm
      · exact (sample_mode n α m hm (by simpa using h) γ).trans (turn_mode m hm γ).symm
  | cons b bs ih =>
      let p (k : ℤ) (β : ℝ) (θ : ℝ) :=
        mode k β θ * (bs.map (height (C.point θ))).prod
      have hp : (m + 1).natAbs + bs.length < n := by
        have hb := Int.natAbs_add_le m 1
        simp at hb
        simp only [List.length_cons] at h
        omega
      have hm : (m - 1).natAbs + bs.length < n := by
        have hb := Int.natAbs_add_le m (-1)
        simp at hb
        simp only [List.length_cons] at h
        omega
      have he :
          (fun θ => mode m γ θ * ((b :: bs).map (height (C.point θ))).prod) =
            (height C.u b / 2) • (p (m + 1) γ + p (m - 1) γ) +
            (height C.v b / 2) • (p (m + 1) (γ - π / 2) + p (m - 1) (γ + π / 2)) := by
        funext θ
        simp only [List.map_cons, List.prod_cons, height_point C θ b, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, p]
        rw [← cos_sub_pi_div_two θ]
        unfold mode
        push_cast
        have hcos := cosine_product ((m : ℝ) * θ + γ) θ
        have hsin := cosine_product ((m : ℝ) * θ + γ) (θ - π / 2)
        ring_nf at hcos hsin ⊢
        linear_combination (height C.u b * (bs.map (height (C.point θ))).prod) * hcos +
          (height C.v b * (bs.map (height (C.point θ))).prod) * hsin
      rw [he]
      simp only [map_add, map_smul, p, ih _ _ hp, ih _ _ hm]

/-- Lemma 19, first assertion. The transformed vertices sum to zero, counting repetitions. -/
theorem multiplied_sum (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ)
    (m : ℕ) (hm : 0 < m) (hmn : m < n) :
    (∑ i : Fin n, (C.point ((m : ℝ) * angle n α i)).val) = (0 : Vec) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm' : (m : ℤ) ≠ 0 := by omega
  have hphase (γ : ℝ) : (∑ i : Fin n, mode (m : ℤ) γ (angle n α i)) = 0 := by
    have h := sample_mode n α (m : ℤ) hm' (by simpa using hmn) γ
    rw [sample_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn')
  have hc : (∑ i : Fin n, cos ((m : ℝ) * angle n α i)) = 0 := by
    simpa [mode] using hphase 0
  have hs : (∑ i : Fin n, sin ((m : ℝ) * angle n α i)) = 0 := by
    simpa only [mode, Int.cast_natCast, neg_div, ← sub_eq_add_neg, cos_sub_pi_div_two]
      using hphase (-π / 2)
  funext j
  simp only [Finset.sum_apply, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Finset.sum_add_distrib, ← Finset.sum_mul, hc, hs, zero_mul, add_zero]

private theorem continuous_height_prod (bs : List Point) :
    Continuous fun x : Point => (bs.map (height x)).prod := by
  induction bs with
  | nil => exact continuous_const
  | cons b bs ih =>
      have coord (i : Fin 3) : Continuous fun x : Point => x.val i :=
        (continuous_apply i).comp continuous_subtype_val
      have hb : Continuous fun x : Point => height x b :=
        (((coord 0).mul continuous_const).add ((coord 1).mul continuous_const)).add
          ((coord 2).mul continuous_const)
      exact hb.mul ih

private theorem continuous_yes_prod (bs : List Point) :
    Continuous fun x : Point => (bs.map (yes x)).prod := by
  induction bs with
  | nil => exact continuous_const
  | cons b bs ih => exact (continuous_yes b).mul ih

set_option linter.unusedVariables false in
/-- Lemma 19, second assertion. Every product of fewer than n ambient heights agrees. -/
theorem polygon_heights (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ)
    (bs : List Point) (h : bs.length < n) :
    uniform (C.vertex n α) (fun x => (bs.map (height x)).prod) =
      C.arc (fun x => (bs.map (height x)).prod) := by
  rw [uniform_eq_sample, arc_eq_turn _ _ (continuous_height_prod bs)]
  simpa [mode] using C.mode_heights n α bs 0 0 (by simpa using h)

/-- Theorem 21, polygon clause. Both least lengths equal the number of vertices. -/
theorem polygon_counts (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ) :
    First (uniform (C.vertex n α)) C.arc n ∧ Exclusion (uniform (C.vertex n α)) C.arc n :=
  by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have he : Exclusion (uniform (C.vertex n α)) C.arc n := by
    simpa using exclusion_uniform _ (C.vertex_injective n α) _ C.arc_prob_pos
  refine ⟨first_of_exclusion he ?_, he⟩
  intro k hk
  exact (agree_iff_heights _ _ _).2 fun bs hbs => C.polygon_heights n hn α bs (by omega)

/-- Example 22. Ask for a no at each of the four vertices in cyclic order. -/
def squareNos (C : GreatCircle) (α : ℝ) : List Point :=
  List.ofFn (fun i : Fin 4 => antipode (C.vertex 4 α i))

/-- Example 22. The all-no probability conditioned on a point of the circle. -/
theorem square_integrand (C : GreatCircle) (α θ : ℝ) :
    ((C.squareNos α).map (yes (C.point θ))).prod = (1 - cos (4 * θ - 4 * α)) / 128 :=
  by
  let t := θ - α
  have h₀ : θ - angle 4 α (0 : Fin 4) = t := by norm_num [angle, t]
  have h₁ : θ - angle 4 α (1 : Fin 4) = t - π / 2 := by norm_num [angle, t]; ring
  have h₂ : θ - angle 4 α (2 : Fin 4) = t - π := by norm_num [angle, t]; ring
  have h₃ : θ - angle 4 α (3 : Fin 4) = t - π / 2 - π := by norm_num [angle, t]; ring
  have hfour : 4 * θ - 4 * α = 2 * (2 * t) := by dsimp [t]; ring
  have hdouble : cos (2 * (2 * t)) = 1 - 8 * (sin t * cos t) ^ 2 := by
    calc
      cos (2 * (2 * t)) = 1 - 2 * sin (2 * t) ^ 2 := by
        rw [cos_two_mul]
        linarith [sin_sq_add_cos_sq (2 * t)]
      _ = 1 - 8 * (sin t * cos t) ^ 2 := by rw [sin_two_mul]; ring
  rw [squareNos, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_four]
  simp only [Function.comp_apply, yes_antipode]
  simp only [yes, vertex, height_point_point, h₀, h₁, h₂, h₃, cos_sub_pi_div_two,
    cos_sub_pi, hfour, hdouble]
  calc
    _ = (1 - cos t ^ 2) * (1 - sin t ^ 2) / 16 := by ring
    _ = _ := by
      rw [show 1 - cos t ^ 2 = sin t ^ 2 by linarith [sin_sq_add_cos_sq t],
        show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
      ring

/-- Example 22, square clause. Through three copies all records agree. The four no
answers distinguish the two sources and have circle probability one in 128. -/
theorem square (C : GreatCircle) (α : ℝ) :
    (∀ k : ℕ, k ≤ 3 → Agree (uniform (C.vertex 4 α)) C.arc k) ∧
    prob (uniform (C.vertex 4 α)) (C.squareNos α) = 0 ∧
    prob C.arc (C.squareNos α) = 1 / 128 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact (agree_iff_heights _ _ _).2 fun bs hbs =>
      C.polygon_heights 4 (by decide) α bs (by omega)
  · rw [prob, uniform_apply]
    have hz (i : Fin 4) : ((C.squareNos α).map (yes (C.vertex 4 α i))).prod = 0 := by
      apply (conditional_eq_zero_iff _ _).2
      simp only [squareNos, List.map_ofFn, List.mem_ofFn, Function.comp_apply, antipode_antipode]
      exact ⟨i, rfl⟩
    simp [hz]
  · rw [prob, C.arc_eq_turn _ (continuous_yes_prod _)]
    have he : (fun θ => ((C.squareNos α).map (yes (C.point θ))).prod) =
        (128 : ℝ)⁻¹ • ((fun _ : ℝ => (1 : ℝ)) - mode 4 (-4 * α)) := by
      funext θ
      rw [C.square_integrand]
      simp [mode, sub_eq_add_neg, div_eq_inv_mul]
    rw [he, map_smul, map_sub, turn_const, turn_mode 4 (by decide), sub_zero, smul_eq_mul,
      mul_one, one_div]

/-- Corollary 31, hexagon clause. Both least lengths are six. -/
theorem hexagon (C : GreatCircle) (α : ℝ) :
    First (uniform (C.vertex 6 α)) C.arc 6 ∧ Exclusion (uniform (C.vertex 6 α)) C.arc 6 :=
  by
  exact C.polygon_counts 6 (by decide) α

end GreatCircle

end FairCoin
