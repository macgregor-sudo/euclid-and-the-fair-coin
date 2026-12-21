module

public import FairCoin.Radial

/-!
# Surface area from planar sections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set

namespace FairCoin

section Cone
namespace Cap

/-- First coordinate and the two remaining coordinates as a complex number. -/
def split (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (x 0, Complex.measurableEquivPi.symm (fun i => x i.succ))

/-- This change of coordinates preserves three-dimensional volume. -/
theorem split_preserving : MeasurePreserving split volume volume := by
  have hs := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have hc := Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hc).comp hs

/-- The second coordinate v is the square of the distance from the origin. -/
def radial (p : ℝ × ℂ) : ℝ × ℝ := (p.1, Complex.normSq p.2 + p.1 ^ 2)

/-- At each v the cut perpendicular to the first axis selects the initial fraction t. -/
def slice (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.1 ≤ (2 * t - 1) * Real.sqrt p.2}

private theorem measurable_radial : Measurable radial :=
  measurable_fst.prodMk ((Complex.continuous_normSq.measurable.comp measurable_snd).add
    (measurable_fst.pow_const 2))

private theorem measurableSet_slice (t : ℝ) : MeasurableSet (slice t) := by
  have hv : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioo 0 1) :=
    measurable_snd measurableSet_Ioo
  exact hv.inter
    ((measurableSet_le (measurable_fst.pow_const 2) measurable_snd).inter
      (measurableSet_le measurable_fst
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd))))

/-- Compute planar sections first, translating squared modulus by z². -/
theorem plane_section (t z : ℝ) :
    volume (Prod.mk z ⁻¹' (radial ⁻¹' slice t)) =
      ENNReal.ofReal Real.pi * volume (Prod.mk z ⁻¹' slice t) := by
  let S := Prod.mk z ⁻¹' slice t
  let shift : ℝ → ℝ := fun v => v + z ^ 2
  have hS : MeasurableSet S := measurable_prodMk_left (measurableSet_slice t)
  have hs : Measurable shift := measurable_id.add_const _
  have hpos : shift ⁻¹' S ⊆ Ici (0 : ℝ) := by
    intro v hv
    have h : z ^ 2 ≤ v + z ^ 2 := hv.2.1
    exact show 0 ≤ v by linarith only [h]
  change volume (Complex.normSq ⁻¹' (shift ⁻¹' S)) = ENNReal.ofReal Real.pi * volume S
  rw [← Measure.map_apply Complex.continuous_normSq.measurable (hs hS),
    map_normSq_volume, smul_apply, smul_eq_mul, Measure.restrict_apply (hs hS),
    inter_eq_left.mpr hpos]
  exact congrArg (ENNReal.ofReal Real.pi * ·) (measure_preimage_add_right volume (z ^ 2) S)

/-- With v fixed, the interval in z shortens by the factor t. -/
theorem length_section {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    volume ((fun z => (z, v)) ⁻¹' slice t) =
      ENNReal.ofReal t * volume ((fun z => (z, v)) ⁻¹' slice 1) := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · have hs (s : ℝ) (hs1 : s ≤ 1) :
        (fun z => (z, v)) ⁻¹' slice s = Icc (-Real.sqrt v) ((2 * s - 1) * Real.sqrt v) := by
      have hmul : (2 * s - 1) * Real.sqrt v ≤ Real.sqrt v := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 2 * s - 1 ≤ 1 by linarith) (Real.sqrt_nonneg v)
      ext z
      change (v ∈ Ioo (0 : ℝ) 1 ∧ z ^ 2 ≤ v ∧ z ≤ (2 * s - 1) * Real.sqrt v) ↔ _
      rw [Real.sq_le hv.1.le]
      exact ⟨fun h => ⟨h.2.1.1, h.2.2⟩, fun h => ⟨hv, ⟨h.1, h.2.trans hmul⟩, h.2⟩⟩
    rw [hs t ht1, hs 1 le_rfl, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul ht0]
    congr 1
    ring
  · have hs (s : ℝ) : (fun z => (z, v)) ⁻¹' slice s = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hz => hv hz.1
    simp only [hs, measure_empty, mul_zero]

/-- Fubini twice expresses the ratio as an equality without division. -/
theorem relative_volume {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volume (radial ⁻¹' slice t) = ENNReal.ofReal t * volume (radial ⁻¹' slice 1) := by
  have hor (s : ℝ) :
      volume (radial ⁻¹' slice s) =
        ENNReal.ofReal Real.pi * (volume : Measure (ℝ × ℝ)) (slice s) := by
    change ((volume : Measure ℝ).prod (volume : Measure ℂ)) (radial ⁻¹' slice s) =
      _ * ((volume : Measure ℝ).prod (volume : Measure ℝ)) (slice s)
    rw [Measure.prod_apply (measurable_radial (measurableSet_slice s)),
      Measure.prod_apply (measurableSet_slice s)]
    simp only [plane_section, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hor t, hor 1]
  change _ * ((volume : Measure ℝ).prod (volume : Measure ℝ)) (slice t) =
    _ * (_ * ((volume : Measure ℝ).prod (volume : Measure ℝ)) (slice 1))
  rw [Measure.prod_apply_symm (measurableSet_slice t),
    Measure.prod_apply_symm (measurableSet_slice 1)]
  simp only [length_section ht, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

/-- The surface patch at the coordinate pole. -/
def patch (t : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | x.val 0 ≤ 2 * t - 1}

private theorem measurableSet_patch (t : ℝ) : MeasurableSet (patch t) :=
  measurableSet_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp
    measurable_subtype_coe) measurable_const

private theorem radial_split_norm (x : EuclideanSpace ℝ (Fin 3)) :
    (radial (split x)).2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [radial, split, Complex.normSq_apply]
  ring

/-- Every first coordinate is bounded in magnitude by the Euclidean norm. -/
private theorem sq_coord_le (x : EuclideanSpace ℝ (Fin 3)) : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← radial_split_norm]
  change x 0 ^ 2 ≤ Complex.normSq (split x).2 + x 0 ^ 2
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

open scoped Pointwise in
/-- The cone from the polar decomposition excludes the origin and the outer sphere. -/
theorem cone_eq (t : ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' patch t) =
      split ⁻¹' (radial ⁻¹' slice t) := by
  ext x
  change x ∈ _ ↔
    (radial (split x)).2 ∈ Ioo (0 : ℝ) 1 ∧
    x 0 ^ 2 ≤ (radial (split x)).2 ∧ x 0 ≤ (2 * t - 1) * Real.sqrt (radial (split x)).2
  rw [radial_split_norm, Real.sqrt_sq (norm_nonneg x)]
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖r • y.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp y.property, mul_one]
    refine ⟨?_, sq_coord_le _, ?_⟩
    · change 0 < ‖r • y.val‖ ^ 2 ∧ ‖r • y.val‖ ^ 2 < 1
      rw [hn]
      exact ⟨sq_pos_of_pos hr.1, (sq_lt_sq₀ hr.1.le zero_le_one).mpr hr.2 |>.trans_eq (one_pow 2)⟩
    · change r * y.val 0 ≤ (2 * t - 1) * ‖r • y.val‖
      rw [hn, mul_comm (2 * t - 1) r]
      exact mul_le_mul_of_nonneg_left hy hr.1.le
  · rintro ⟨hv, _, hx⟩
    have hr : 0 < ‖x‖ := by
      by_contra! hang
      have hz : ‖x‖ = 0 := le_antisymm hang (norm_nonneg x)
      simp [hz] at hv
    let y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
    refine ⟨‖x‖, ⟨hr, ?_⟩, y.val, ⟨y, ?_, rfl⟩, ?_⟩
    · apply (sq_lt_sq₀ hr.le zero_le_one).mp
      simpa using hv.2
    · change ‖x‖⁻¹ * x 0 ≤ 2 * t - 1
      rw [← div_eq_inv_mul, div_le_iff₀ hr]
      exact hx
    · change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The normalized area of the coordinate patch. -/
theorem patch_measure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sphereProb (EuclideanSpace ℝ (Fin 3)) (patch t) = ENNReal.ofReal t := by
  have hfull : patch 1 = univ := by
    apply eq_univ_of_forall
    intro x
    have hsq := sq_coord_le x.val
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow] at hsq
    change x.val 0 ≤ 2 * 1 - 1
    norm_num
    simpa using ((Real.sq_le zero_le_one).mp hsq).2
  have hs (s : ℝ) :
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (patch s) =
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ENNReal) *
          volume (radial ⁻¹' slice s) := by
    rw [Measure.toSphere_apply' _ (measurableSet_patch s), cone_eq,
      ← Measure.map_apply split_preserving.measurable (measurable_radial (measurableSet_slice s)),
      split_preserving.map_eq]
  have hr : sphereProb (EuclideanSpace ℝ (Fin 3)) (patch t) =
      ENNReal.ofReal t * sphereProb (EuclideanSpace ℝ (Fin 3)) (patch 1) := by
    rw [sphereProb, smul_apply, smul_apply, hs t, hs 1, relative_volume ht]
    simp only [smul_eq_mul]
    ring
  simpa [hfull] using hr

end Cap

end Cone

private abbrev Cartesian := EuclideanSpace ℝ (Fin 3)

private theorem continuous_spherePoint : Continuous spherePoint :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val).subtype_mk _

private theorem norm_point (b : Point) : ‖(WithLp.toLp 2 b.val : Cartesian)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
  simpa only [PiLp.toLp_apply, dot, pow_two] using b.property

/-- The total area fraction is one. -/
instance surface_isProbabilityMeasure : IsProbabilityMeasure surface :=
  (Measure.isProbabilityMeasure_map_iff continuous_spherePoint.measurable.aemeasurable).mpr
    inferInstance

private theorem continuous_integrable {f : Point → ℝ} (hf : Continuous f) : Integrable f surface := by
  let : CompactSpace Point :=
    Function.Surjective.compactSpace continuous_spherePoint fun b =>
      ⟨⟨WithLp.toLp 2 b.val, mem_sphere_zero_iff_norm.mpr (norm_point b)⟩, Subtype.ext rfl⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Comparison of continuous observables on the sphere. -/
theorem area_mono {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) : area f ≤ area g := by
  have hf' := continuous_integrable hf
  have hg' := continuous_integrable hg
  rw [area, lawOf_apply _ _ hf', lawOf_apply _ _ hg']
  exact integral_mono hf' hg' hle

private theorem axis_height (b : Point) :
    ∃ R : Cartesian ≃ₗᵢ[ℝ] Cartesian,
      ∀ x : sphere (0 : Cartesian) 1, (R x.val) 0 = height (spherePoint x) b := by
  let v : Cartesian := WithLp.toLp 2 b.val
  let e : Cartesian := EuclideanSpace.single 0 1
  let R := Submodule.reflection (ℝ ∙ (v - e))ᗮ
  have he : ‖e‖ = 1 := by simp [e]
  have hR : R v = e := Submodule.reflection_sub ((norm_point b).trans he.symm)
  refine ⟨R, fun x => ?_⟩
  calc
    (R x.val) 0 = inner ℝ (R x.val) e := by simp [e, EuclideanSpace.inner_single_right]
    _ = inner ℝ x.val v := by rw [← hR, LinearIsometryEquiv.inner_map_map]
    _ = height (spherePoint x) b := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, v, height, dot, spherePoint, mul_comm]

/-- The cap in an arbitrary direction is the inverse image of the coordinate cap. -/
private theorem surface_initial (b : Point) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    surface ((fun x => yes x b) ⁻¹' Iic t) = ENNReal.ofReal t := by
  obtain ⟨R, hR⟩ := axis_height b
  have hpre : spherePoint ⁻¹' ((fun x => yes x b) ⁻¹' Iic t) =
      sphereAct R ⁻¹' Cap.patch t := by
    ext x
    change (1 + height (spherePoint x) b) / 2 ≤ t ↔ (R x.val) 0 ≤ 2 * t - 1
    rw [hR]
    constructor <;> intro h <;> linarith only [h]
  rw [surface, Measure.map_apply continuous_spherePoint.measurable
      ((continuous_yes b).measurable measurableSet_Iic), hpre,
    (sphereAct_preserving R).measure_preimage (Cap.measurableSet_patch t).nullMeasurableSet,
    Cap.patch_measure ht]

/-- Proposition 14. The normalized position of the foot has uniform length law. -/
theorem surface_map_yes (b : Point) :
    surface.map (fun x => yes x b) = volume.restrict (Icc (0 : ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (continuous_yes b).measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases ht₀ : t < 0
  · have hleft : (fun x => yes x b) ⁻¹' Iic t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => (not_le.mpr ht₀) ((yes_mem x b).1.trans hx)
    have hright : Iic t ∩ Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => (not_le.mpr ht₀) (hx.2.1.trans hx.1)
    rw [hleft, hright, measure_empty, measure_empty]
  · by_cases ht₁ : 1 < t
    · have hleft : (fun x => yes x b) ⁻¹' Iic t = univ :=
        eq_univ_of_forall fun x => (yes_mem x b).2.trans ht₁.le
      have hright : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
        inter_eq_right.mpr fun x hx => hx.2.trans ht₁.le
      rw [hleft, hright, measure_univ, Real.volume_Icc]
      norm_num
    · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩
      have hs : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
        ext x
        exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans ht.2⟩⟩
      rw [surface_initial b ht, hs, Real.volume_Icc, sub_zero]

/-- Proposition 14. Every initial interval includes its endpoint. -/
theorem surface_cap (b : Point) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    surface.real {x | yes x b ≤ t} = t := by
  change (surface ((fun x => yes x b) ⁻¹' Iic t)).toReal = t
  rw [surface_initial b ht, ENNReal.toReal_ofReal ht.1]

/-- Proposition 14. The area of the cap on the side of the opposite pole equals the reading.
Archimedes, *On the Sphere and Cylinder*, I.42–43 and I.33. -/
theorem surface_cap_height (x b : Point) :
    surface.real {y | height y b ≤ height x b} = yes x b := by
  have hs : {y | height y b ≤ height x b} = {y | yes y b ≤ yes x b} := by
    ext y
    change height y b ≤ height x b ↔ (1 + height y b) / 2 ≤ (1 + height x b) / 2
    constructor <;> intro h <;> linarith only [h]
  rw [hs, surface_cap b (yes_mem x b)]

/-- Proposition 17. A single point has no surface area. -/
instance surface_nullSingleton : NullSingletonClass surface where
  measure_singleton x := by
    have hsubset : {x} ⊆ (fun y => yes y x) ⁻¹' {1} := by
      intro y hy
      rw [mem_singleton_iff.mp hy]
      exact yes_self x
    apply le_antisymm (measure_mono hsubset |>.trans_eq ?_) zero_le
    rw [← Measure.map_apply (continuous_yes x).measurable (measurableSet_singleton _),
      surface_map_yes x, Measure.restrict_apply (measurableSet_singleton _)]
    exact le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_singleton _)) zero_le

private theorem area_of_yes (b : Point) {g : ℝ → ℝ} (hg : Continuous g) :
    area (fun x => g (yes x b)) = ∫ u in (0 : ℝ)..1, g u := by
  have hi : Integrable (fun x => g (yes x b)) surface :=
    continuous_integrable (hg.comp (continuous_yes b))
  rw [area, lawOf_apply _ _ hi, ← integral_map (continuous_yes b).measurable.aemeasurable hg.aestronglyMeasurable,
    surface_map_yes, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Corollary 15, analytic form, including the empty product. -/
theorem area_yes_pow (b : Point) (k : ℕ) :
    area (fun x => yes x b ^ k) = 1 / ((k : ℝ) + 1) := by
  rw [area_of_yes b (g := fun u => u ^ k) (continuous_id.pow k), integral_pow]
  simp

/-- Corollary 15. One fixed draw for the whole record and one fresh draw per test. -/
theorem area_repeat (b : Point) (k : ℕ) :
    q area b k = 1 / ((k : ℝ) + 1) ∧
    (prob area [b]) ^ k = (1 / 2 : ℝ) ^ k := by
  refine ⟨area_yes_pow b k, ?_⟩
  have h := area_yes_pow b 1
  simp only [pow_one, Nat.cast_one] at h
  change (area (fun x => yes x b * 1)) ^ k = _
  simp only [mul_one, h]
  norm_num

/-- Proposition 29. Signed moments in every direction. -/
theorem area_height_pow (b : Point) (k : ℕ) :
    area (fun x => height x b ^ k) =
      if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  have hh : (fun x => height x b ^ k) = fun x => (2 * yes x b - 1) ^ k := by
    funext x
    congr 1
    rw [yes]
    ring
  rw [hh, area_of_yes b (g := fun u => (2 * u - 1) ^ k) (by fun_prop)]
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_mul_add (f := fun u : ℝ => u ^ k)
    (c := 2) (by norm_num) (-1)]
  norm_num only [mul_zero, zero_add, mul_one, smul_eq_mul, Nat.reduceAdd]
  rw [integral_pow]
  by_cases he : Even k
  · simp only [he, ↓reduceIte, pow_succ (-1 : ℝ), he.neg_pow, one_pow, one_mul,
      sub_neg_eq_add]
    ring
  · have hk : Even (k + 1) := Nat.even_add_one.mpr he
    simp [he, hk.neg_pow]

end FairCoin
