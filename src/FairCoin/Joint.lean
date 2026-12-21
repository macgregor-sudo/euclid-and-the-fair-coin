module

public import FairCoin.Three
import Mathlib.Algebra.Order.Chebyshev

/-!
# Two orthogonal symmetric directions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

private def constantWords : Finset Word :=
  Finset.univ.filter fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2

private def distinctWords : Finset Word :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

private theorem constantWords_card : constantWords.card = 3 := by decide

private theorem distinctWords_card : distinctWords.card = 6 := by decide

private theorem words_disjoint : Disjoint constantWords distinctWords := by
  refine Finset.disjoint_left.mpr fun t ht hu => ?_
  exact (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp ht).2.1

private theorem normSq_invSqrt (r : ℝ) (hr : 0 ≤ r) :
    Complex.normSq ((Real.sqrt r : ℂ)⁻¹) = r⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr]

/-- Cauchy–Schwarz for the real and imaginary parts of a complex sum. -/
private theorem normSq_sum_le (s : Finset Word) (z : Row) :
    Complex.normSq (∑ t ∈ s, z t) ≤ (s.card : ℝ) * ∑ t ∈ s, Complex.normSq (z t) := by
  simp only [Complex.normSq_apply, ← pow_two]
  change (Complex.reAddGroupHom (∑ t ∈ s, z t)) ^ 2 +
    (Complex.imAddGroupHom (∑ t ∈ s, z t)) ^ 2 ≤ _
  rw [map_sum, map_sum, Finset.sum_add_distrib, mul_add]
  exact add_le_add (sq_sum_le_card_mul_sum_sq (s := s) (f := fun t => (z t).re))
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun t => (z t).im))

private theorem normSq_normalized_sum_le (s : Finset Word) (z : Row) (hs : s.card ≠ 0) :
    Complex.normSq ((Real.sqrt (s.card : ℝ) : ℂ)⁻¹ * (∑ t ∈ s, z t)) ≤
      ∑ t ∈ s, Complex.normSq (z t) := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [Complex.normSq_mul, normSq_invSqrt _ (by positivity)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * ∑ t ∈ s, Complex.normSq (z t)) :=
      mul_le_mul_of_nonneg_left (normSq_sum_le s z) (by positivity)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private theorem joint_apply_zero (z : Row) :
    applyRow (joint 0) z = (Real.sqrt 3 : ℂ)⁻¹ * ∑ t ∈ constantWords, z t := by
  unfold applyRow constantWords
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.1 = t.2.1 ∧ t.2.1 = t.2.2 <;> simp [joint, ht]

private theorem joint_apply_one (z : Row) :
    applyRow (joint 1) z = (Real.sqrt 6 : ℂ)⁻¹ * ∑ t ∈ distinctWords, z t := by
  unfold applyRow distinctWords
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 <;> simp [joint, ht]

private theorem joint_effect : IsEffect joint := by
  intro z
  rw [Fin.sum_univ_two, joint_apply_zero, joint_apply_one]
  have hconstant := normSq_normalized_sum_le constantWords z (by simp [constantWords_card])
  have hdistinct := normSq_normalized_sum_le distinctWords z (by simp [distinctWords_card])
  rw [constantWords_card] at hconstant
  rw [distinctWords_card] at hdistinct
  exact (add_le_add hconstant hdistinct).trans (by
    rw [← Finset.sum_union words_disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
      Complex.normSq_nonneg (z t))

private theorem joint_pencil (i : Fin 2) : InPencil (joint i) := by
  fin_cases i <;> intro x <;>
    norm_num [cubic, applyRow, productRow, joint, Fintype.sum_prod_type, Fin.sum_univ_three,
      diagonal, mixed, sumCubes, xyz] <;> ring

private theorem joint_weight : (∑ i, weight (joint i)) = 1 / 5 := by
  have hdiagonal : diagonal (joint 0) = (Real.sqrt 3 : ℂ)⁻¹ := by simp [diagonal, joint]
  have hmixed : mixed (joint 1) = 6 * (Real.sqrt 6 : ℂ)⁻¹ := by
    norm_num [mixed, joint]
    ring
  have hmixed_zero : mixed (joint 0) = 0 := by norm_num [mixed, joint]
  have hdiagonal_one : diagonal (joint 1) = 0 := by simp [diagonal, joint]
  rw [Fin.sum_univ_two]
  simp only [weight, hdiagonal, hmixed, hmixed_zero, hdiagonal_one,
    Complex.normSq_zero, Complex.normSq_mul]
  rw [normSq_invSqrt _ (by norm_num), normSq_invSqrt _ (by norm_num)]
  norm_num [Complex.normSq_ofNat]

/-- The two normalized rows give a joint measurement attaining one fifth. -/
theorem joint_witness :
    IsEffect joint ∧ (∀ i, InPencil (joint i)) ∧ (∑ i, weight (joint i)) = 1 / 5 :=
  ⟨joint_effect, joint_pencil, joint_weight⟩

end FairCoin.Qutrit.Three
