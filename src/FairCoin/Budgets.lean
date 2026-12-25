module

public import FairCoin.Three

/-!
# Bounds on the coefficients of an effect
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

private def constantWords : Row := fun t =>
  if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then 1 else 0

private def distinctWords : Row := fun t =>
  if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 then 1 else 0

private def signedWords : Row := fun t =>
  if t = (0,1,2) ∨ t = (1,2,0) ∨ t = (2,0,1) then 1
  else if t = (0,2,1) ∨ t = (1,0,2) ∨ t = (2,1,0) then -1 else 0

private theorem diagonal_coefficients (a : Row) (ha : InPencil a) :
    a (1,1,1) = diagonal a ∧ a (2,2,2) = diagonal a := by
  constructor
  · simpa (config := { decide := true })
      [cubic, applyRow, productRow, sumCubes, xyz, Fintype.sum_prod_type, Fin.sum_univ_three]
      using ha (fun j => if j = 1 then 1 else 0)
  · simpa (config := { decide := true })
      [cubic, applyRow, productRow, sumCubes, xyz, Fintype.sum_prod_type, Fin.sum_univ_three]
      using ha (fun j => if j = 2 then 1 else 0)

/-- A contraction has at most one unit of squared norm in each of the two
symmetric directions and in the alternating direction. -/
theorem budgets {n : ℕ} (T : Fin n → Row) (hc : IsEffect T) (h : ∀ i, InPencil (T i)) :
    (∑ i, Complex.normSq (diagonal (T i))) ≤ 1 / 3 ∧
    (∑ i, Complex.normSq (mixed (T i))) ≤ 6 ∧
    (∑ i, Complex.normSq (alternating (T i))) ≤ 6 := by
  constructor
  · have happly (i : Fin n) :
        applyRow (T i) constantWords = 3 * diagonal (T i) := by
      obtain ⟨h1, h2⟩ := diagonal_coefficients (T i) (h i)
      simp (config := { decide := true })
        [applyRow, constantWords, Fintype.sum_prod_type, Fin.sum_univ_three, h1, h2,
          diagonal]
      ring
    have hconstant := hc constantWords
    rw [show (∑ t, Complex.normSq (constantWords t)) = 3 by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num [constantWords]] at hconstant
    simp_rw [happly, Complex.normSq_mul] at hconstant
    rw [← Finset.mul_sum] at hconstant
    norm_num [Complex.normSq_ofNat] at hconstant
    linarith
  · constructor
    · have hmixed := hc distinctWords
      have happly (i : Fin n) : applyRow (T i) distinctWords = mixed (T i) := by
        simp (config := { decide := true })
          [applyRow, distinctWords, mixed, Fintype.sum_prod_type, Fin.sum_univ_three]
        ring
      rw [show (∑ t, Complex.normSq (distinctWords t)) = 6 by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
        norm_num [distinctWords]] at hmixed
      simpa only [happly] using hmixed
    · have hsigned := hc signedWords
      have happly (i : Fin n) : applyRow (T i) signedWords = alternating (T i) := by
        simp (config := { decide := true })
          [applyRow, signedWords, alternating, Fintype.sum_prod_type, Fin.sum_univ_three]
        ring
      rw [show (∑ t, Complex.normSq (signedWords t)) = 6 by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
        norm_num [signedWords]] at hsigned
      simpa only [happly] using hsigned

end FairCoin.Qutrit.Three
