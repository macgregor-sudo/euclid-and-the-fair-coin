module

public import FairCoin.Basic

/-!
# Rotation invariance and the squared complex modulus
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set

namespace FairCoin

section Round
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- In a positive dimensional space the area has positive finite mass. -/
instance sphereProb_isProbabilityMeasure [Nontrivial E] :
    IsProbabilityMeasure (sphereProb E) := by
  constructor
  rw [sphereProb, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

variable {E}

/-- Restriction of a real linear isometry to the unit sphere. -/
def sphereAct (R : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨R x.val, mem_sphere_zero_iff_norm.mpr
    ((R.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩

open scoped Pointwise in
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem preimage_cone (R : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereAct R ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, heq⟩
    refine ⟨r, hr, _, ⟨sphereAct R.symm y, ?_, rfl⟩, ?_⟩
    · change sphereAct R (sphereAct R.symm y) ∈ s
      rwa [show sphereAct R (sphereAct R.symm y) = y from
        Subtype.ext (R.apply_symm_apply y.val)]
    · change r • R.symm y.val = x
      change r • y.val = R x at heq
      rw [← R.symm.map_smul, heq, R.symm_apply_apply]
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereAct R y, hy, rfl⟩, (R.map_smul _ _).symm⟩

/-- Invariance holds for the full real orthogonal group. -/
theorem sphereAct_preserving (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereAct R) (sphereProb E) (sphereProb E) := by
  have hm : Measurable (sphereAct R) :=
    (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, sphereProb, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs, ← preimage_cone]
  rw [R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

end Round

/-- An interval of squared moduli is a closed disk with its inner open disk removed. -/
private theorem normSq_preimage_Icc {a b : ℝ} (hb : 0 ≤ b) :
    Complex.normSq ⁻¹' Icc a b =
      closedBall (0 : ℂ) (Real.sqrt b) \ ball 0 (Real.sqrt (max a 0)) := by
  ext z
  simp only [mem_preimage, mem_Icc, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg b),
    ← sq_lt_sq₀ (norm_nonneg z) (Real.sqrt_nonneg (max a 0)),
    Real.sq_sqrt hb, Real.sq_sqrt (le_max_right a 0), Complex.sq_norm, not_lt, max_le_iff]
  exact ⟨fun h => ⟨h.2, h.1, Complex.normSq_nonneg z⟩, fun h => ⟨h.2.1, h.1⟩⟩

private theorem Icc_inter_nonnegative (a b : ℝ) :
    Icc a b ∩ Ici (0 : ℝ) = Icc (max a 0) b := by
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
  tauto

private theorem map_normSq_Icc {a b : ℝ} (hab : a ≤ b) :
    ((volume : Measure ℂ).map Complex.normSq) (Icc a b) =
      ENNReal.ofReal Real.pi * volume (Icc a b ∩ Ici (0 : ℝ)) := by
  rw [Measure.map_apply Complex.continuous_normSq.measurable measurableSet_Icc]
  by_cases hb : 0 ≤ b
  · have hm : max a 0 ≤ b := max_le hab hb
    rw [normSq_preimage_Icc hb, measure_sdiff,
      Complex.volume_closedBall, Complex.volume_ball,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg b),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg (max a 0)),
      Real.sq_sqrt hb, Real.sq_sqrt (le_max_right a 0),
      Icc_inter_nonnegative, Real.volume_Icc]
    · have hpi : ENNReal.ofReal Real.pi = (NNReal.pi : ENNReal) :=
        NNReal.coe_real_pi ▸ ENNReal.ofReal_coe_nnreal
      rw [← hpi, mul_comm _ (ENNReal.ofReal Real.pi), mul_comm (ENNReal.ofReal (max a 0)),
        ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul Real.pi_pos.le,
        ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (le_max_right a 0)),
        ← mul_sub, ENNReal.ofReal_mul Real.pi_pos.le]
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (Real.sqrt_le_sqrt hm))
    · exact isOpen_ball.measurableSet.nullMeasurableSet
    · exact measure_ball_lt_top.ne
  · have hleft : Complex.normSq ⁻¹' Icc a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hb ((Complex.normSq_nonneg z).trans hz.2)
    have hright : Icc a b ∩ Ici (0 : ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb (hx.2.trans hx.1.2)
    rw [hleft, hright, measure_empty, measure_empty, mul_zero]

/-- Shared with Proposition 32. Squared modulus sends planar area to a constant times length. -/
theorem map_normSq_volume :
    (volume : Measure ℂ).map (fun z : ℂ => Complex.normSq z) =
    ENNReal.ofReal Real.pi • volume.restrict (Ici (0 : ℝ)) := by
  apply Measure.ext_of_Icc'
  · intro a b hab
    rw [map_normSq_Icc hab, Icc_inter_nonnegative, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro a b hab
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc]
    exact map_normSq_Icc hab

end FairCoin
