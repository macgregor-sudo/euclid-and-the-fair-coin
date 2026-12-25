module

public import FairCoin.Cubic
public import FairCoin.Factor
public import FairCoin.CubicMean
public import FairCoin.Joint
public import FairCoin.Orders
public import FairCoin.Budgets

/-!
# Greatest probability of acceptance at three copies

The theorem here is outside the seven statements selected for comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

/-- The greatest probabilities of acceptance at a fixed length of three copies,
excluding all nine inputs. -/
theorem sharp_rates (B : Frame) :
    (∀ (n : ℕ) (T : Fin n → Row), IsEffect T → Excludes B T →
      success B T ≤ 1 / 5 ∧ (Separable T → success B T ≤ 1 / 10)) ∧
    (IsEffect joint ∧ Excludes B joint ∧ success B joint = 1 / 5) ∧
    (IsEffect separate ∧ Separable separate ∧ Excludes B separate ∧ success B separate = 1 / 10) := by
  have excl {n : ℕ} (T : Fin n → Row) :
      Excludes B T ↔ ∀ i, InPencil (T i) := by
    exact forall_congr' fun i => pencil_iff B (T i)
  refine ⟨?_, ?_, ?_⟩
  · intro n T hc he
    have hp := (excl T).mp he
    rw [success_formula B T hp]
    obtain ⟨hd, hm, ha⟩ := budgets T hc hp
    constructor
    · simp only [weight, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      linarith
    · intro hs
      have h : ∑ i, 60 * weight (T i) ≤ 6 := by
        refine le_trans (Finset.sum_le_sum ?_) ha
        intro i _
        obtain ⟨u,v,w,hi⟩ := hs i
        simpa only [hi] using factor_bound u v w (hi ▸ hp i)
      rw [← Finset.mul_sum] at h
      linarith
  · obtain ⟨hc,hp,hw⟩ := joint_witness
    exact ⟨hc, (excl joint).mpr hp, (success_formula B joint hp).trans hw⟩
  · obtain ⟨hc,hs,hp,hw⟩ := separate_witness
    exact ⟨hc, hs, (excl separate).mpr hp, (success_formula B separate hp).trans hw⟩

end FairCoin.Qutrit.Three
