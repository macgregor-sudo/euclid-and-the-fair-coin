module

public import FairCoin.Three

/-!
# Cubics through the nine Hesse points
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

/-- The coefficient of the monomial with two copies of coordinate `i` and one of `j`. -/
private def pairCoeff (a : Row) (i j : Fin 3) : ℂ :=
  a (i,i,j) + a (i,j,i) + a (j,i,i)

private theorem cubic_coefficients (a : Row) (x : Coord) :
    cubic a x =
      diagonal a * x 0 ^ 3 + a (1,1,1) * x 1 ^ 3 + a (2,2,2) * x 2 ^ 3 +
      pairCoeff a 0 1 * x 0 ^ 2 * x 1 + pairCoeff a 1 0 * x 1 ^ 2 * x 0 +
      pairCoeff a 1 2 * x 1 ^ 2 * x 2 + pairCoeff a 2 1 * x 2 ^ 2 * x 1 +
      pairCoeff a 2 0 * x 2 ^ 2 * x 0 + pairCoeff a 0 2 * x 0 ^ 2 * x 2 +
      mixed a * xyz x := by
  simp only [cubic, applyRow, productRow, Fintype.sum_prod_type, Fin.sum_univ_three,
    diagonal, pairCoeff, mixed, xyz]
  ring

private theorem omega_quadratic : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp [pow_two, omega, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two, omega, Complex.mul_im]
    ring

private theorem omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_quadratic

private theorem omega_sq_ne : omega ^ 2 ≠ omega := by
  intro h
  have hi := congrArg Complex.im h
  simp [pow_two, omega, Complex.mul_im] at hi
  have hs : 0 < Real.sqrt 3 := by positivity
  linarith

private theorem phase_cube (p : Fin 3) : (-(omega ^ p.val)) ^ 3 = -1 := by
  rw [neg_pow, ← pow_mul, Nat.mul_comm, pow_mul, omega_cube]
  norm_num

/-- The three phases determine a binary cubic on a coordinate line. -/
private theorem binary_coefficients (A b c D : ℂ)
    (h : ∀ p : Fin 3, let t := -(omega ^ p.val); A + b * t + c * t ^ 2 + D * t ^ 3 = 0) :
    A = D ∧ b = 0 ∧ c = 0 := by
  have hz (p : Fin 3) :
      A - D - b * omega ^ p.val + c * (omega ^ p.val) ^ 2 = 0 := by
    have hp := h p
    dsimp only at hp
    rw [phase_cube p] at hp
    linear_combination hp
  have h4 : (omega ^ 2) ^ 2 = omega := by
    linear_combination omega * omega_cube
  have h0 : A - D - b + c = 0 := by simpa using hz 0
  have h1 : A - D - b * omega + c * omega ^ 2 = 0 := by simpa using hz 1
  have h2 : A - D - b * omega ^ 2 + c * omega = 0 := by simpa [h4] using hz 2
  have hdiag : A = D := by
    linear_combination (1 / 3 : ℂ) * (h0 + h1 + h2 + (b - c) * omega_quadratic)
  have hbc : b = c := by
    linear_combination hdiag - h0
  have hb : b = 0 := by
    have hp : b * (omega ^ 2 - omega) = 0 := by
      rw [← hbc, hdiag] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr omega_sq_ne)
  exact ⟨hdiag, hb, hbc ▸ hb⟩

/-- Unnormalized coordinates on the line with missing index `i`. -/
private def lineCoords (i : Fin 3) (t : ℂ) : Coord :=
  fun j => if j = i + 1 then 1 else if j = i + 2 then t else 0

private theorem cubic_line (a : Row) (i : Fin 3) (t : ℂ) :
    cubic a (lineCoords i t) =
      a (i+1,i+1,i+1) + pairCoeff a (i+1) (i+2) * t +
      pairCoeff a (i+2) (i+1) * t ^ 2 + a (i+2,i+2,i+2) * t ^ 3 := by
  fin_cases i <;> rw [cubic_coefficients] <;>
    norm_num [lineCoords, pairCoeff, diagonal, xyz] <;> ring

private theorem coords_hesse (B : Frame) (i p j : Fin 3) :
    coords B (hesse B (i,p)) j =
      (Real.sqrt 2 : ℂ)⁻¹ * lineCoords i (-(omega ^ p.val)) j := by
  have delta (k : Fin 3) : inner ℂ (B j) (B k) = if j = k then 1 else 0 := by
    split
    · next hjk => subst k; simp [inner_self_eq_norm_sq_to_K, B.norm_eq_one]
    · exact B.orthonormal.inner_eq_zero ‹j ≠ k›
  change B.repr ((Real.sqrt 2 : ℂ)⁻¹ • (B (i + 1) - omega ^ p.val • B (i + 2))) j = _
  rw [B.repr_apply_apply]
  simp only [inner_smul_right, inner_sub_right, delta, lineCoords]
  have hne : i + 1 ≠ i + 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (add_left_cancel h)
  by_cases h1 : j = i + 1
  · simp [h1, hne]
  · by_cases h2 : j = i + 2 <;> simp [h1, h2]

private theorem cubic_hesse (B : Frame) (a : Row) (i p : Fin 3) :
    cubic a (coords B (hesse B (i,p))) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * cubic a (lineCoords i (-(omega ^ p.val))) := by
  simp only [cubic, applyRow, productRow, coords_hesse, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Vanishing on the nine Hesse rays is exactly membership in the span of x³+y³+z³ and xyz. -/
theorem pencil_iff (B : Frame) (a : Row) :
    (∀ l, cubic a (coords B (hesse B l)) = 0) ↔ InPencil a := by
  constructor
  · intro h
    have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 ≠ 0 := by
      exact pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))))
    have coefficients (i : Fin 3) :
        a (i+1,i+1,i+1) = a (i+2,i+2,i+2) ∧
        pairCoeff a (i+1) (i+2) = 0 ∧ pairCoeff a (i+2) (i+1) = 0 := by
      apply binary_coefficients
      intro p
      have hp := h (i,p)
      rw [cubic_hesse] at hp
      dsimp only
      rw [← cubic_line]
      exact (mul_eq_zero.mp hp).resolve_left hs
    have h12 := coefficients 0
    have h20 := coefficients 1
    have h01 := coefficients 2
    norm_num at h12 h20 h01
    intro x
    simp only [cubic_coefficients, ← h01.1, h20.1, h01.2.1, h01.2.2, h12.2.1, h12.2.2,
      h20.2.1, h20.2.2, zero_mul, add_zero, diagonal, sumCubes]
    ring
  · rintro h ⟨i, p⟩
    rw [cubic_hesse, h]
    fin_cases i <;> norm_num [sumCubes, xyz, lineCoords, phase_cube]

end FairCoin.Qutrit.Three
