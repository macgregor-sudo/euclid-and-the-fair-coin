module

public import FairCoin.Three

/-!
# All six orders of the basis outcomes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

/-- The ordered outcomes are distinct and exhaust the words with no repeated letter. -/
theorem orders_exact :
    Function.Injective orders ∧ ∀ t, (∃ i, orders i = t) ↔
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  change (∀ i j : Fin 6, orders i = orders j → i = j) ∧ _
  decide

private theorem separate_apply (i : Fin 6) (z : Row) :
    applyRow (separate i) z = z (orders i) := by
  simp [applyRow, separate, ite_mul]

private theorem separate_cubic (i : Fin 6) (x : Coord) :
    cubic (separate i) x = xyz x := by
  rw [cubic, separate_apply]
  fin_cases i <;> simp [orders, productRow, xyz, mul_assoc, mul_comm, mul_left_comm]

private theorem separate_diagonal (i : Fin 6) : diagonal (separate i) = 0 := by
  fin_cases i <;> norm_num [diagonal, separate, orders]

private theorem separate_mixed (i : Fin 6) : mixed (separate i) = 1 := by
  fin_cases i <;> norm_num [mixed, separate, orders]

/-- Acceptance of all six orders is a separable effect. Its weights sum to one
tenth. By `success_formula` this is its probability of acceptance for a uniform pure qutrit. -/
theorem separate_witness :
    IsEffect separate ∧ Separable separate ∧ (∀ i, InPencil (separate i)) ∧
      (∑ i, weight (separate i)) = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    simp only [separate_apply]
    calc
      _ = ∑ t ∈ Finset.univ.image orders, Complex.normSq (z t) := by
        rw [Finset.sum_image (fun i _ j _ hij => orders_exact.1 hij)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => Complex.normSq_nonneg (z t))
  · intro i
    rcases h : orders i with ⟨a, b, c⟩
    refine ⟨fun j => if j = a then 1 else 0, fun j => if j = b then 1 else 0,
      fun j => if j = c then 1 else 0, ?_⟩
    funext t
    rcases t with ⟨d, e, f⟩
    simp only [separate, productRow, h, Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro i x
    simp [separate_cubic, separate_diagonal, separate_mixed]
  · norm_num [weight, separate_diagonal, separate_mixed, Complex.normSq_one]

/-- Each single order gives the probability of the record in Example 34. -/
theorem ordered_chance (B : Frame) (i : Fin 6) (μ : Measure UnitVec) :
    (∫ x, Complex.normSq (cubic (separate i) (coords B x)) ∂μ) = chance μ (basisRecord B) := by
  unfold chance
  apply integral_congr_ae
  filter_upwards [] with x
  simp [separate_cubic, xyz, Complex.normSq_mul, coords, B.repr_apply_apply,
    Complex.sq_norm, basisRecord, factor, axis, born, mul_assoc]

end FairCoin.Qutrit.Three
