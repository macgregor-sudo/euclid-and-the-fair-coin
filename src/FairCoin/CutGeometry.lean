module

public import FairCoin.Cuts

/-!
# Geometry of the distribution of the three parts made by two uniform cuts

The first and last intervals determine the middle one. Their joint upper tails
are square areas, and the linear map `plot` takes the barycentric triangle to the
equilateral triangle with a constant area scale.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin.Qutrit

open MeasureTheory Set
open scoped ENNReal Kronecker Matrix Matrix.Norms.Elementwise ComplexConjugate

/-- Finite planar measures are determined by the upper rectangles. -/
private theorem ext_upper_rectangles (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ∀ s t : ℝ, μ (Ici s ×ˢ Ici t) = ν (Ici s ×ˢ Ici t)) : μ = ν := by
  let fstStrip (ρ : Measure (ℝ × ℝ)) (t : ℝ) :=
    (ρ.restrict (univ ×ˢ Ici t)).map Prod.fst
  have fst_apply (ρ : Measure (ℝ × ℝ)) (t : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
      fstStrip ρ t S = ρ (S ×ˢ Ici t) := by
    change ((ρ.restrict (univ ×ˢ Ici t)).map Prod.fst) S = _
    rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
    congr 1
    ext p
    simp
  have fst_eq (t : ℝ) : fstStrip μ t = fstStrip ν t := by
    have : IsFiniteMeasure (fstStrip μ t) := by unfold fstStrip; infer_instance
    apply Measure.ext_of_Ici
    intro s
    rw [fst_apply _ _ _ measurableSet_Ici, fst_apply _ _ _ measurableSet_Ici]
    exact h s t
  apply Measure.ext_prod
  intro S T hS hT
  let sndStrip (ρ : Measure (ℝ × ℝ)) := (ρ.restrict (S ×ˢ univ)).map Prod.snd
  have snd_apply (ρ : Measure (ℝ × ℝ)) (U : Set ℝ) (hU : MeasurableSet U) :
      sndStrip ρ U = ρ (S ×ˢ U) := by
    change ((ρ.restrict (S ×ˢ univ)).map Prod.snd) U = _
    rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (measurable_snd hU)]
    congr 1
    ext p
    simp [and_comm]
  have : IsFiniteMeasure (sndStrip μ) := by unfold sndStrip; infer_instance
  have he : sndStrip μ = sndStrip ν := by
    apply Measure.ext_of_Ici
    intro t
    rw [snd_apply _ _ measurableSet_Ici, snd_apply _ _ measurableSet_Ici,
      ← fst_apply μ t S hS, ← fst_apply ν t S hS, fst_eq]
  rw [← snd_apply μ T hT, ← snd_apply ν T hT, he]

private def outerLengths (p : ℝ × ℝ) : ℝ × ℝ :=
  (min p.1 p.2, 1 - max p.1 p.2)

private theorem outerLengths_measurable : Measurable outerLengths := by
  unfold outerLengths
  fun_prop

private theorem bary_measurable : Measurable bary := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [bary] <;> fun_prop

/-- Both cuts must lie between the left threshold and one minus the right threshold. -/
private theorem cuts_rectangle (s t : ℝ) :
    (cuts.map outerLengths) (Ici s ×ˢ Ici t) =
      ENNReal.ofReal (max (1 - max s 0 - max t 0) 0 ^ 2) := by
  let I := Icc (0 : ℝ) 1
  let J := Icc (max s 0) (1 - max t 0)
  have hpre : outerLengths ⁻¹' (Ici s ×ˢ Ici t) ∩ (I ×ˢ I) = J ×ˢ J := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Icc, outerLengths,
      max_le_iff, le_min_iff, I, J]
    constructor
    · rintro ⟨⟨⟨hs₁, hs₂⟩, ht⟩, ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩⟩
      have hb : max p.1 p.2 ≤ 1 - max t 0 := by
        rw [le_sub_comm, max_le_iff]
        exact ⟨ht, sub_nonneg.mpr (max_le h₁' h₂')⟩
      exact ⟨⟨⟨hs₁, h₁⟩, (le_max_left _ _).trans hb⟩,
        ⟨⟨hs₂, h₂⟩, (le_max_right _ _).trans hb⟩⟩
    · rintro ⟨⟨⟨hs₁, h₁⟩, ht₁⟩, ⟨⟨hs₂, h₂⟩, ht₂⟩⟩
      have h0 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
      have ht : t ≤ max t 0 := le_max_left _ _
      exact ⟨⟨⟨hs₁, hs₂⟩, by linarith [max_le ht₁ ht₂]⟩,
        ⟨⟨h₁, by linarith⟩, ⟨h₂, by linarith⟩⟩⟩
  rw [Measure.map_apply outerLengths_measurable (measurableSet_Ici.prod measurableSet_Ici),
    cuts, Measure.prod_restrict, Measure.restrict_apply
      (outerLengths_measurable (measurableSet_Ici.prod measurableSet_Ici)), hpre,
    Measure.prod_prod]
  simp only [J, Real.volume_Icc]
  let d := 1 - max s 0 - max t 0
  rw [show 1 - max t 0 - max s 0 = d by dsimp [d]; ring]
  have hd : ENNReal.ofReal d = ENNReal.ofReal (max d 0) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [hd, ← ENNReal.ofReal_mul (le_max_right d 0), ← pow_two]

/-- Negative thresholds impose no condition on the two nonnegative coordinates. -/
private theorem triangle_rectangle_clamped (s t : ℝ) :
    ((2 : ℝ≥0∞) • volume.restrict triangle) (Ici s ×ˢ Ici t) =
      ENNReal.ofReal (max (1 - max s 0 - max t 0) 0 ^ 2) := by
  rw [← triangle_rectangle _ _ (le_max_right s 0) (le_max_right t 0),
    smul_apply, smul_apply, Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici),
    Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici)]
  congr 2
  ext p
  simp only [mem_inter_iff, mem_prod, mem_Ici, triangle, mem_ofPred_eq, max_le_iff]
  tauto

/-- Proposition 32. Sorted cut lengths have the very same joint law. -/
theorem lengths_law : cuts.map lengths = triangleLaw := by
  have h : cuts.map outerLengths = (2 : ℝ≥0∞) • volume.restrict triangle := by
    have : IsFiniteMeasure cuts := by unfold cuts; infer_instance
    have : IsFiniteMeasure (cuts.map outerLengths) := inferInstance
    exact ext_upper_rectangles _ _ fun s t =>
      (cuts_rectangle s t).trans (triangle_rectangle_clamped s t).symm
  have hcomp : bary ∘ outerLengths = lengths := by
    funext p i
    fin_cases i <;> simp [bary, outerLengths, lengths]
  rw [triangleLaw, ← h, Measure.map_map bary_measurable outerLengths_measurable, hcomp]

private theorem pop_measurable (B : Frame) : Measurable (pop B) := by
  apply Measurable.of_eval
  intro i
  unfold pop born
  fun_prop

private theorem plot_measurable : Measurable plot := by
  unfold plot
  fun_prop

/-- Proposition 32. The drawn point has normalized area law on the equilateral triangle. -/
theorem equilateral_law (B : Frame) :
    haar.map (plot ∘ pop B) =
      ENNReal.ofReal (4 / Real.sqrt 3) • volume.restrict ((plot ∘ bary) '' triangle) := by
  let r := Real.sqrt 3
  have hr : 0 < r := by dsimp [r]; positivity
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; r / 2, 0]
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := e.conj A.toLin'
  have he : (L : (ℝ × ℝ) → ℝ × ℝ) = plot ∘ bary := by
    funext p
    rw [show L p = e (A.toLin' (e.symm p)) from rfl, Matrix.toLin'_apply]
    change ((A *ᵥ ![p.1, p.2]) 0, (A *ᵥ ![p.1, p.2]) 1) = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, plot, bary, r]
    constructor <;> ring
  have hdet : LinearMap.det L = -r / 2 := by
    rw [show L = (e : _ →ₗ[ℝ] _) ∘ₗ A.toLin' ∘ₗ (e.symm : _ →ₗ[ℝ] _) from rfl,
      LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two]
    simp [A, neg_div]
  have hdet' : LinearMap.det L ≠ 0 := by rw [hdet]; exact div_ne_zero (neg_ne_zero.mpr hr.ne') two_ne_zero
  have hL := L.continuous_of_finiteDimensional.measurable
  have himage : MeasurableSet (L '' triangle) := by
    have hm : MeasurableSet triangle := by
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    let E := (L.equivOfDetNeZero hdet').toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    exact E.measurableEmbedding.measurableSet_image.mpr hm
  have hpre : L ⁻¹' (L '' triangle) = triangle :=
    preimage_image_eq _ (L.equivOfDetNeZero hdet').injective
  have hrestrict : (volume.restrict triangle).map L =
      ((volume : Measure (ℝ × ℝ)).map L).restrict (L '' triangle) := by
    rw [Measure.restrict_map hL himage, hpre]
  rw [← Measure.map_map plot_measurable (pop_measurable B), population_law, triangleLaw,
    Measure.map_map plot_measurable bary_measurable, ← he, Measure.map_smul _ hL.aemeasurable,
    hrestrict, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet',
    Measure.restrict_smul, smul_smul, hdet, abs_inv, abs_of_nonpos (by linarith : -r / 2 ≤ 0)]
  congr 1
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  change 2 * (-(-r / 2))⁻¹ = 4 / r
  field_simp
  norm_num

private theorem pop_sum (B : Frame) (x : UnitVec) : ∑ i, pop B x i = 1 := by
  have h := EuclideanSpace.norm_sq_eq (B.repr x.val)
  rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp x.property, one_pow] at h
  simpa only [pop, born, axis, B.repr_apply_apply] using h.symm

/-- Proposition 32. The plotted point has the prescribed subtriangle area fractions. -/
theorem area_fractions (B : Frame) (x : UnitVec) :
    let a := ((1 / 2, Real.sqrt 3 / 2) : ℝ × ℝ)
    let b := ((0, 0) : ℝ × ℝ)
    let c := ((1, 0) : ℝ × ℝ)
    let p := plot (pop B x)
    let d := doubleArea a b c
    0 < d ∧ doubleArea p b c / d = pop B x 0 ∧
      doubleArea p c a / d = pop B x 1 ∧ doubleArea p a b / d = pop B x 2 := by
  let q := pop B x
  let r := Real.sqrt 3 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hq (i : Fin 3) : 0 ≤ q i := sq_nonneg _
  have hsum : q 0 + q 1 + q 2 = 1 := by simpa only [Fin.sum_univ_three] using pop_sum B x
  have hplot : plot (pop B x) = (q 0 / 2 + q 2, q 0 * r) := by
    simp only [plot, q, r, mul_div_assoc]
  dsimp only
  rw [hplot]
  change 0 < doubleArea (1 / 2, r) (0, 0) (1, 0) ∧
    doubleArea (q 0 / 2 + q 2, q 0 * r) (0, 0) (1, 0) /
      doubleArea (1 / 2, r) (0, 0) (1, 0) = q 0 ∧
    doubleArea (q 0 / 2 + q 2, q 0 * r) (1, 0) (1 / 2, r) /
      doubleArea (1 / 2, r) (0, 0) (1, 0) = q 1 ∧
    doubleArea (q 0 / 2 + q 2, q 0 * r) (1 / 2, r) (0, 0) /
      doubleArea (1 / 2, r) (0, 0) (1, 0) = q 2
  have hd : doubleArea (1 / 2, r) (0, 0) (1, 0) = r := by
    calc
      _ = |r| := by unfold doubleArea; congr 1; ring
      _ = _ := abs_of_pos hr
  have h₀ : doubleArea (q 0 / 2 + q 2, q 0 * r) (0, 0) (1, 0) = q 0 * r := by
    calc
      _ = |q 0 * r| := by
        unfold doubleArea
        congr 1
        ring
      _ = _ := abs_of_nonneg (mul_nonneg (hq 0) hr.le)
  have h₁ : doubleArea (q 0 / 2 + q 2, q 0 * r) (1, 0) (1 / 2, r) = q 1 * r := by
    calc
      _ = |q 1 * r| := by
        unfold doubleArea
        congr 1
        linear_combination -r * hsum
      _ = _ := abs_of_nonneg (mul_nonneg (hq 1) hr.le)
  have h₂ : doubleArea (q 0 / 2 + q 2, q 0 * r) (1 / 2, r) (0, 0) = q 2 * r := by
    calc
      _ = |q 2 * r| := by
        unfold doubleArea
        congr 1
        ring
      _ = _ := abs_of_nonneg (mul_nonneg (hq 2) hr.le)
  rw [hd, h₀, h₁, h₂]
  simp [mul_div_cancel_right₀ _ hr.ne', hr]

end FairCoin.Qutrit
