module

public import FairCoin.Three

/-!
# Averages of cubic amplitudes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

-- Changing the sign of one coordinate is an orthogonal transformation of the sphere.
private def flip (B : Frame) (j : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  let repr : E ≃ₗᵢ[ℝ] E := ⟨B.repr.toLinearEquiv.restrictScalars ℝ, B.repr.norm_map⟩
  let sign : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin 3 =>
    if k = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℂ
  repr.trans (sign.trans repr.symm)

private theorem coords_flip (B : Frame) (j k : Fin 3) (x : UnitVec) :
    coords B (sphereAct (flip B j) x) k =
      if k = j then -coords B x k else coords B x k := by
  simp only [coords, sphereAct, flip, LinearIsometryEquiv.trans_apply]
  change B.repr (B.repr.symm _) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : k = j <;> simp [h] <;> rfl

private theorem continuous_coord (B : Frame) (j : Fin 3) :
    Continuous (fun x : UnitVec => coords B x j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) j).comp
    (B.repr.continuous.comp continuous_subtype_val)

private theorem integrable_haar {f : UnitVec → ℝ} (hf : Continuous f) :
    Integrable f haar := by
  let : CompactSpace UnitVec := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem normSq_coords (B : Frame) (j : Fin 3) (x : UnitVec) :
    Complex.normSq (coords B x j) = pop B x j := by
  change Complex.normSq (B.repr x.val j) = ‖inner ℂ (B j) x.val‖ ^ 2
  rw [OrthonormalBasis.repr_apply_apply, Complex.sq_norm]

private theorem coordinate_moment (B : Frame) (j : Fin 3) :
    (∫ x, Complex.normSq (coords B x j) ^ 3 ∂haar) = 1 / 10 := by
  have h := repeated_haar (axis B j) 3
  norm_num at h
  simpa only [normSq_coords, pop, repeated] using h

private theorem product_moment (B : Frame) :
    (∫ x, Complex.normSq (xyz (coords B x)) ∂haar) = 1 / 60 := by
  simpa [chance, basisRecord, factor, xyz, Complex.normSq_mul, normSq_coords, pop,
    mul_assoc] using basis_haar B

-- The four sign patterns have orthogonal columns, so the cross terms cancel.
private theorem four_signs (u v w t : ℂ) :
    Complex.normSq (u + v + w + t) + Complex.normSq (-u + v + w - t) +
      Complex.normSq (u - v + w - t) + Complex.normSq (u + v - w - t) =
    4 * (Complex.normSq u + Complex.normSq v + Complex.normSq w + Complex.normSq t) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem integral_four {f g h k : UnitVec → ℝ} (hf : Integrable f haar)
    (hg : Integrable g haar) (hh : Integrable h haar) (hk : Integrable k haar) :
    (∫ x, f x + g x + h x + k x ∂haar) =
      (∫ x, f x ∂haar) + (∫ x, g x ∂haar) + (∫ x, h x ∂haar) + (∫ x, k x ∂haar) := by
  have hfg : (∫ x, f x + g x ∂haar) = (∫ x, f x ∂haar) + ∫ x, g x ∂haar :=
    integral_add hf hg
  have hfgh : (∫ x, f x + g x + h x ∂haar) =
      (∫ x, f x + g x ∂haar) + ∫ x, h x ∂haar := integral_add (hf.add hg) hh
  have hfghk : (∫ x, f x + g x + h x + k x ∂haar) =
      (∫ x, f x + g x + h x ∂haar) + ∫ x, k x ∂haar :=
    integral_add ((hf.add hg).add hh) hk
  rw [hfghk, hfgh, hfg]

private theorem continuous_pencil (B : Frame) (a b : ℂ) :
    Continuous (fun x : UnitVec =>
      Complex.normSq (a * sumCubes (coords B x) + b * xyz (coords B x))) := by
  have hc := continuous_coord B
  exact Complex.continuous_normSq.comp
    ((continuous_const.mul ((((hc 0).pow 3).add ((hc 1).pow 3)).add ((hc 2).pow 3))).add
      (continuous_const.mul (((hc 0).mul (hc 1)).mul (hc 2))))

private theorem pencil_moment (B : Frame) (a b : ℂ) :
    (∫ x, Complex.normSq (a * sumCubes (coords B x) + b * xyz (coords B x)) ∂haar) =
      3 * Complex.normSq a / 10 + Complex.normSq b / 60 := by
  let u (j : Fin 3) (x : UnitVec) := a * coords B x j ^ 3
  let t (x : UnitVec) := b * xyz (coords B x)
  let f (x : UnitVec) := Complex.normSq (a * sumCubes (coords B x) + t x)
  let g (j : Fin 3) (x : UnitVec) := f (sphereAct (flip B j) x)
  let m (j : Fin 3) (x : UnitVec) := Complex.normSq (u j x)
  let p (x : UnitVec) := Complex.normSq (t x)
  have hc := continuous_coord B
  have ht : Continuous t := by
    unfold t xyz
    exact continuous_const.mul (((hc 0).mul (hc 1)).mul (hc 2))
  have hf : Continuous f := continuous_pencil B a b
  have hfi := integrable_haar hf
  have hgi (j : Fin 3) : Integrable (g j) haar := integrable_haar <|
    hf.comp (((flip B j).continuous.comp continuous_subtype_val).subtype_mk _)
  have hgi_eq (j : Fin 3) : (∫ x, g j x ∂haar) = ∫ x, f x ∂haar := by
    have h : MeasurePreserving (sphereAct (flip B j)) haar haar :=
      sphereAct_preserving (flip B j)
    change (∫ x, f (sphereAct (flip B j) x) ∂haar) = _
    rw [← integral_map_of_stronglyMeasurable h.measurable hf.stronglyMeasurable, h.map_eq]
  have hm (j : Fin 3) : Integrable (m j) haar := integrable_haar <|
    Complex.continuous_normSq.comp (continuous_const.mul ((hc j).pow 3))
  have hp : Integrable p haar := integrable_haar (Complex.continuous_normSq.comp ht)
  have hmean_m (j : Fin 3) : (∫ x, m j x ∂haar) = Complex.normSq a * (1 / 10) := by
    simp only [m, u, Complex.normSq_mul, map_pow, integral_const_mul, coordinate_moment]
  have hmean_p : (∫ x, p x ∂haar) = Complex.normSq b * (1 / 60) := by
    simp only [p, t, Complex.normSq_mul, integral_const_mul, product_moment]
  have hpoint (x : UnitVec) :
      f x + g 0 x + g 1 x + g 2 x = 4 * (m 0 x + m 1 x + m 2 x + p x) := by
    have hbase : f x = Complex.normSq (u 0 x + u 1 x + u 2 x + t x) := by
      apply congrArg Complex.normSq
      unfold sumCubes u
      ring
    have hzero : g 0 x = Complex.normSq (-u 0 x + u 1 x + u 2 x - t x) := by
      apply congrArg Complex.normSq
      norm_num [g, f, t, u, sumCubes, xyz, coords_flip]
      ring
    have hone : g 1 x = Complex.normSq (u 0 x - u 1 x + u 2 x - t x) := by
      apply congrArg Complex.normSq
      norm_num [g, f, t, u, sumCubes, xyz, coords_flip]
      ring
    have htwo : g 2 x = Complex.normSq (u 0 x + u 1 x - u 2 x - t x) := by
      apply congrArg Complex.normSq
      norm_num [g, f, t, u, sumCubes, xyz, coords_flip]
      ring
    rw [hbase, hzero, hone, htwo]
    exact four_signs (u 0 x) (u 1 x) (u 2 x) (t x)
  have hsum := congrArg (fun k : UnitVec → ℝ => ∫ x, k x ∂haar) (funext hpoint)
  change (∫ x, f x + g 0 x + g 1 x + g 2 x ∂haar) =
    (∫ x, 4 * (m 0 x + m 1 x + m 2 x + p x) ∂haar) at hsum
  rw [integral_four hfi (hgi 0) (hgi 1) (hgi 2), hgi_eq 0, hgi_eq 1, hgi_eq 2,
    integral_const_mul, integral_four (hm 0) (hm 1) (hm 2) hp,
    hmean_m 0, hmean_m 1, hmean_m 2, hmean_p] at hsum
  change (∫ x, f x ∂haar) = _
  linarith only [hsum]

/-- Haar averaging of the sum of the squared moduli of the linear forms on
identical inputs. -/
theorem success_formula (B : Frame) {n : ℕ} (T : Fin n → Row) (h : ∀ i, InPencil (T i)) :
    success B T = ∑ i, weight (T i) := by
  have hrow (i : Fin n) (x : UnitVec) :
      cubic (T i) (coords B x) =
        diagonal (T i) * sumCubes (coords B x) + mixed (T i) * xyz (coords B x) :=
    h i (coords B x)
  unfold success
  simp only [hrow]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => pencil_moment B (diagonal (T i)) (mixed (T i))
  · intro i _
    exact integrable_haar (continuous_pencil B (diagonal (T i)) (mixed (T i)))

end FairCoin.Qutrit.Three
