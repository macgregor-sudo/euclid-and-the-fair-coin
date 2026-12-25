module

public import FairCoin.CutGeometry

/-!
# Population tails and moments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace FairCoin.Qutrit

open MeasureTheory Set
open scoped ENNReal

/-- The barycentric map is affine in the two planar coordinates. -/
private theorem continuous_bary_map : Continuous bary := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun p : ℝ × ℝ => p.1
    fun_prop
  · change Continuous fun p : ℝ × ℝ => 1 - p.1 - p.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ => p.2
    fun_prop

/-- Each population is continuous in the unit vector. -/
private theorem continuous_pop_map (B : Frame) : Continuous (pop B) := by
  apply continuous_pi
  intro i
  unfold pop born
  fun_prop

/-- Sorting two cuts and taking successive differences are continuous. -/
private theorem continuous_lengths_map : Continuous lengths := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun p : ℝ × ℝ => min p.1 p.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ => max p.1 p.2 - min p.1 p.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ => 1 - max p.1 p.2
    fun_prop

/-- The triangle is closed in the unit square. -/
private theorem compact_triangle : IsCompact triangle := by
  apply isCompact_Icc.of_isClosed_subset (s := Icc ((0, 0) : ℝ × ℝ) (1, 1))
  · exact (isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_const continuous_snd).inter <|
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
  · intro p hp
    change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 at hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.2.1, hp.2.2], by linarith [hp.1, hp.2.2]⟩⟩

/-- Proposition 32. The probability that the first population is at least t,
including both threshold endpoints. -/
theorem population_tail (B : Frame) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    haar {x | t ≤ pop B x 0} = ENNReal.ofReal ((1 - t) ^ 2) := by
  let s : Set (Fin 3 → ℝ) := {p | t ≤ p 0}
  have hs : MeasurableSet s := measurableSet_Ici.preimage (measurable_pi_apply 0)
  have hmap := congrArg (fun ν : Measure (Fin 3 → ℝ) => ν s) (population_law B)
  change haar.map (pop B) s = triangleLaw s at hmap
  rw [Measure.map_apply (continuous_pop_map B).measurable hs, triangleLaw,
    Measure.map_apply continuous_bary_map.measurable hs] at hmap
  change haar {x | t ≤ pop B x 0} =
    ((2 : ℝ≥0∞) • volume.restrict triangle) {p : ℝ × ℝ | t ≤ p.1} at hmap
  rw [hmap]
  have hcap :
      ((2 : ℝ≥0∞) • volume.restrict triangle) {p : ℝ × ℝ | t ≤ p.1} =
        ((2 : ℝ≥0∞) • volume.restrict triangle) (Ici t ×ˢ Ici 0) := by
    have hm : MeasurableSet {p : ℝ × ℝ | t ≤ p.1} :=
      measurableSet_Ici.preimage measurable_fst
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply hm,
      Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici)]
    congr 2
    ext p
    change (t ≤ p.1 ∧ p ∈ triangle) ↔ ((t ≤ p.1 ∧ 0 ≤ p.2) ∧ p ∈ triangle)
    exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [hcap, triangle_rectangle t 0 ht.1 le_rfl, sub_zero, max_eq_left (sub_nonneg.mpr ht.2)]

/-- Slice the planar triangle at its first coordinate. -/
private theorem integral_triangle_slice (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ p in triangle, f p) = ∫ a in (0 : ℝ)..1, ∫ c in (0 : ℝ)..(1 - a), f (a, c) := by
  have hs := compact_triangle.measurableSet
  have hi : Integrable (triangle.indicator f) (volume : Measure (ℝ × ℝ)) :=
    (hf.continuousOn.integrableOn_compact compact_triangle).integrable_indicator hs
  rw [← integral_indicator hs, Measure.volume_eq_prod] at ⊢
  rw [Measure.volume_eq_prod] at hi
  rw [integral_prod _ hi, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  change (∫ c, triangle.indicator f (a, c)) = _
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · have hslice : (fun c => triangle.indicator f (a, c)) =
        (Icc 0 (1 - a)).indicator (fun c => f (a, c)) := by
      funext c
      have hm : (a, c) ∈ triangle ↔ c ∈ Icc 0 (1 - a) := by
        change (0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ 1) ↔ (0 ≤ c ∧ c ≤ 1 - a)
        constructor
        · rintro ⟨_, hc, hs⟩
          exact ⟨hc, by linarith⟩
        · rintro ⟨hc, hsum⟩
          exact ⟨ha.1, hc, by linarith⟩
      by_cases hc : c ∈ Icc 0 (1 - a)
      · rw [indicator_of_mem (hm.mpr hc), indicator_of_mem hc]
      · rw [indicator_of_notMem (fun h => hc (hm.mp h)), indicator_of_notMem hc]
    rw [hslice, integral_indicator measurableSet_Icc, indicator_of_mem ha,
      intervalIntegral.integral_of_le (sub_nonneg.mpr ha.2), integral_Icc_eq_integral_Ioc]
  · have hslice : (fun c => triangle.indicator f (a, c)) = fun _ => 0 := by
      funext c
      apply indicator_of_notMem
      intro hc
      change 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ 1 at hc
      exact ha ⟨hc.1, by linarith [hc.2.1, hc.2.2]⟩
    rw [hslice, integral_zero, indicator_of_notMem ha]

/-- Twice the integral over the planar triangle computes an expectation under
the distribution of the populations of a uniform pure qutrit. -/
private theorem triangleLaw_integral (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    (∫ p, f p ∂triangleLaw) = 2 * ∫ a in (0 : ℝ)..1, ∫ c in (0 : ℝ)..(1 - a),
      f (bary (a, c)) := by
  rw [triangleLaw, integral_map_of_stronglyMeasurable continuous_bary_map.measurable
    hf.stronglyMeasurable, integral_smul_measure,
    integral_triangle_slice (fun p => f (bary p)) (hf.comp continuous_bary_map)]
  norm_num [smul_eq_mul]

/-- The first population has density twice one minus that population. -/
private theorem triangle_power (k : ℕ) :
    (∫ p : Fin 3 → ℝ, p 0 ^ k ∂triangleLaw) = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [triangleLaw_integral (fun p => p 0 ^ k) (by fun_prop)]
  change 2 * (∫ a in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - a), a ^ k) = _
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpoly (a : ℝ) : (1 - a) * a ^ k = a ^ k - a ^ (k + 1) := by rw [pow_succ]; ring
  simp_rw [hpoly]
  have hc (n : ℕ) : Continuous (fun a : ℝ => a ^ n) := by fun_prop
  rw [intervalIntegral.integral_sub ((hc k).intervalIntegrable _ _)
    ((hc (k + 1)).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num [zero_pow (Nat.succ_ne_zero _)]
  field_simp
  ring

/-- The product of the three populations integrates by two polynomial antiderivatives. -/
private theorem triangle_product :
    (∫ p : Fin 3 → ℝ, p 0 * p 1 * p 2 ∂triangleLaw) = 1 / 60 := by
  rw [triangleLaw_integral (fun p => p 0 * p 1 * p 2) (by fun_prop)]
  change 2 * (∫ a in (0 : ℝ)..1, ∫ c in (0 : ℝ)..(1 - a), a * (1 - a - c) * c) = _
  have hslice (a : ℝ) :
      (∫ c in (0 : ℝ)..(1 - a), a * (1 - a - c) * c) = a * (1 - a) ^ 3 / 6 := by
    let F (c : ℝ) := a * ((1 - a) * c ^ 2 / 2 - c ^ 3 / 3)
    have hd (c : ℝ) : HasDerivAt F (a * (1 - a - c) * c) c := by
      unfold F
      convert (((hasDerivAt_pow 2 c).const_mul (1 - a)).div_const 2).sub
        ((hasDerivAt_pow 3 c).div_const 3) |>.const_mul a using 1
      ring
    have hc : Continuous (fun c : ℝ => a * (1 - a - c) * c) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hd c) (hc.intervalIntegrable _ _)]
    dsimp [F]
    ring
  simp_rw [hslice]
  let F (a : ℝ) := a ^ 2 / 12 - a ^ 3 / 6 + a ^ 4 / 8 - a ^ 5 / 30
  have hd (a : ℝ) : HasDerivAt F (a * (1 - a) ^ 3 / 6) a := by
    unfold F
    convert ((((hasDerivAt_pow 2 a).div_const 12).sub ((hasDerivAt_pow 3 a).div_const 6)).add
      ((hasDerivAt_pow 4 a).div_const 8)).sub ((hasDerivAt_pow 5 a).div_const 30)
      using 1
    ring
  have hc : Continuous (fun a : ℝ => a * (1 - a) ^ 3 / 6) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hc.intervalIntegrable _ _)]
  norm_num [F]

/-- Any unit vector can be the first vector of an orthonormal basis. -/
private theorem exists_frame_axis (b : UnitVec) : ∃ B : Frame, axis B 0 = b := by
  let u : Fin 3 → E := fun _ => b.val
  let s : Set (Fin 3) := {0}
  have hn : ‖b.val‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have ho : Orthonormal ℂ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro i j
    have heq : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    subst j
    simp [u, hn]
  obtain ⟨B, hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [E])
  exact ⟨B, Subtype.ext (hB 0 (Set.mem_singleton 0))⟩

/-- Proposition 32. All repeated-test moments for an arbitrary direction, including k = 0. -/
theorem repeated_haar (b : UnitVec) (k : ℕ) :
    repeated haar b k = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  obtain ⟨B, rfl⟩ := exists_frame_axis b
  unfold repeated
  change (∫ x, pop B x 0 ^ k ∂haar) = _
  have hf : Continuous fun p : Fin 3 → ℝ => p 0 ^ k := by fun_prop
  rw [← integral_map_of_stronglyMeasurable (continuous_pop_map B).measurable hf.stronglyMeasurable,
    population_law B]
  exact triangle_power k

/-- Proposition 32. Three different basis tests on three copies. -/
theorem basis_haar (B : Frame) : chance haar (basisRecord B) = 1 / 60 := by
  have hf : Continuous fun p : Fin 3 → ℝ => p 0 * p 1 * p 2 := by fun_prop
  have hprod (x : UnitVec) : ((basisRecord B).map (factor x)).prod =
      pop B x 0 * pop B x 1 * pop B x 2 := by
    simp [basisRecord, factor, pop, mul_assoc]
  simp only [chance, hprod]
  rw [← integral_map_of_stronglyMeasurable (continuous_pop_map B).measurable hf.stronglyMeasurable,
    population_law B]
  exact triangle_product

/-- Proposition 32. One pair of cuts serves all copies. Averaged over the cuts, all k tests
at A answer yes with chance 2/((k+1)(k+2)), and three tests at A, B, C in turn all answer
yes with chance 1/60. -/
theorem fixed_cut_moments (k : ℕ) :
    (∫ p, lengths p 0 ^ k ∂cuts) = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    (∫ p, lengths p 0 * lengths p 1 * lengths p 2 ∂cuts) = 1 / 60 := by
  have hf : Continuous fun p : Fin 3 → ℝ => p 0 ^ k := by fun_prop
  have hg : Continuous fun p : Fin 3 → ℝ => p 0 * p 1 * p 2 := by fun_prop
  constructor
  · rw [← integral_map_of_stronglyMeasurable continuous_lengths_map.measurable
      hf.stronglyMeasurable, lengths_law]
    exact triangle_power k
  · rw [← integral_map_of_stronglyMeasurable continuous_lengths_map.measurable
      hg.stronglyMeasurable, lengths_law]
    exact triangle_product

end FairCoin.Qutrit
