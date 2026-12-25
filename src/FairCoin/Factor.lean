module

public import FairCoin.Three

/-!
# Products of three linear forms and the alternating coefficient
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

private def linear (u x : Coord) : ℂ :=
  u 0 * x 0 + u 1 * x 1 + u 2 * x 2

private theorem cubic_product (u v w x : Coord) :
    cubic (productRow u v w) x = linear u x * linear v x * linear w x := by
  simp only [cubic, applyRow, Fintype.sum_prod_type, productRow, Fin.sum_univ_three, linear]
  ring

private def basis (i : Fin 3) : Coord := fun k => if i = k then 1 else 0

private theorem linear_basis (u : Coord) (i : Fin 3) :
    linear u (basis i) = u i := by
  fin_cases i <;> simp [basis, linear]

private theorem linear_add (u x y : Coord) :
    linear u (x + y) = linear u x + linear u y := by
  simp only [linear, Pi.add_apply]
  ring

private theorem linear_zero (u : Coord) : linear u 0 = 0 := by
  simp [linear]

/-- The second difference with its value at the origin removed is the Hessian entry
of a homogeneous cubic. This formula includes coincident directions. -/
private def hessian (f : Coord → ℂ) (x : Coord) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    (f (x + basis i + basis j) - f (x + basis i) - f (x + basis j) + f x) -
    (f (basis i + basis j) - f (basis i) - f (basis j) + f 0)

private def pencilHessian (a b : ℂ) (x : Coord) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![6 * a * x 0, b * x 2, b * x 1;
     b * x 2, 6 * a * x 1, b * x 0;
     b * x 1, b * x 0, 6 * a * x 2]

private theorem hessian_pencil (a b : ℂ) (x : Coord) :
    hessian (fun y => a * sumCubes y + b * xyz y) x = pencilHessian a b x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessian, pencilHessian, basis, sumCubes, xyz, Pi.add_apply] <;> ring

private theorem det_pencilHessian (a b : ℂ) (x : Coord) :
    (pencilHessian a b x).det =
      (216 * a ^ 3 + 2 * b ^ 3) * xyz x - 6 * a * b ^ 2 * sumCubes x := by
  simp [Matrix.det_fin_three, pencilHessian, xyz, sumCubes]
  ring

private def rows (u v w : Coord) : Matrix (Fin 3) (Fin 3) ℂ := ![u, v, w]

private theorem det_rows (u v w : Coord) :
    (rows u v w).det = alternating (productRow u v w) := by
  rw [Matrix.det_fin_three]
  simp [rows, productRow, alternating]
  ring

private theorem hessian_product (u v w x : Coord) :
    hessian (fun y => linear u y * linear v y * linear w y) x =
      (rows u v w)ᵀ * pencilHessian 0 1 ![linear u x, linear v x, linear w x] *
        rows u v w := by
  ext i j
  simp only [hessian, linear_add, linear_basis, linear_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  simp [rows, pencilHessian]
  ring

private theorem determinant_identity (u v w : Coord) (h : InPencil (productRow u v w))
    (x : Coord) :
    (216 * diagonal (productRow u v w) ^ 3 + 2 * mixed (productRow u v w) ^ 3) * xyz x -
        6 * diagonal (productRow u v w) * mixed (productRow u v w) ^ 2 * sumCubes x =
      2 * alternating (productRow u v w) ^ 2 *
        (diagonal (productRow u v w) * sumCubes x + mixed (productRow u v w) * xyz x) := by
  have hcubic := funext (cubic_product u v w)
  have hpencil := funext h
  have hm := hessian_product u v w x
  rw [← hcubic, hpencil, hessian_pencil] at hm
  have hd := congrArg Matrix.det hm
  rw [det_pencilHessian, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_rows, det_pencilHessian] at hd
  rw [← h x, cubic_product]
  simp [xyz, sumCubes] at hd ⊢
  linear_combination hd

private theorem normSq_pow_eq {z w : ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : z ^ n = w ^ n) : Complex.normSq z = Complex.normSq w := by
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hn).mp
  simpa only [map_pow] using congrArg Complex.normSq h

/-- For a product row through the Hesse points the alternating part bounds its mean. -/
theorem factor_bound (u v w : Coord) (h : InPencil (productRow u v w)) :
    60 * weight (productRow u v w) ≤ Complex.normSq (alternating (productRow u v w)) := by
  let a := diagonal (productRow u v w)
  let b := mixed (productRow u v w)
  let d := alternating (productRow u v w)
  change 60 * (3 * Complex.normSq a / 10 + Complex.normSq b / 60) ≤ Complex.normSq d
  have hdet (x : Coord) :
      (216 * a ^ 3 + 2 * b ^ 3) * xyz x - 6 * a * b ^ 2 * sumCubes x =
        2 * d ^ 2 * (a * sumCubes x + b * xyz x) :=
    determinant_identity u v w h x
  have h₁ := hdet (fun _ => 1)
  norm_num [xyz, sumCubes] at h₁
  by_cases ha : a = 0
  · rw [ha]
    by_cases hb : b = 0
    · simpa [hb] using Complex.normSq_nonneg d
    · have hmul : (d ^ 2 - b ^ 2) * b = 0 := by
        rw [ha] at h₁
        linear_combination -h₁ / 2
      have hp : d ^ 2 = b ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb)
      rw [normSq_pow_eq (by decide : 2 ≠ 0) hp]
      norm_num
      ring_nf
      exact le_rfl
  · have h₀ := hdet (basis 0)
    norm_num [xyz, sumCubes, basis] at h₀
    have hmul : (d ^ 2 + 3 * b ^ 2) * a = 0 := by
      linear_combination -h₀ / 2
    have hd : d ^ 2 = -3 * b ^ 2 := by
      have he := (mul_eq_zero.mp hmul).resolve_right ha
      linear_combination he
    have hb : b ^ 3 = (-3 * a) ^ 3 := by
      rw [hd] at h₁
      linear_combination h₁ / 8
    have hbSq : Complex.normSq b = 9 * Complex.normSq a := by
      have he := normSq_pow_eq (by decide : 3 ≠ 0) hb
      norm_num [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofNat] at he
      exact he
    have hdSq : Complex.normSq d = 3 * Complex.normSq b := by
      have hbNonneg := Complex.normSq_nonneg b
      apply (pow_left_inj₀ (Complex.normSq_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
      have he := congrArg Complex.normSq hd
      simp only [map_pow, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofNat] at he
      linear_combination he
    rw [hbSq, hdSq, hbSq]
    ring_nf
    exact le_rfl

end FairCoin.Qutrit.Three
