module

public import FairCoin.Solids
public import FairCoin.Polygon

/-!
# Comparing a finite source with surface area

The record and score identities apply to many linear functionals.
Here the uniform source is normalized surface area and the weights are probabilities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace FairCoin

/-- Proposition 17. Every finite record has positive probability under surface area. -/
theorem area_positive (bs : List Point) : 0 < prob area bs :=
  prob_pos_of_nullSingleton surface bs

variable {ι : Type} [Fintype ι]

/-- Proposition 17 for the two uniform sources, with arbitrary positive weights. -/
theorem one_per_point (v : ι → Point) (hv : Function.Injective v) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    Exclusion (weighted v w) area (Fintype.card ι) ∧
    ∀ C : GreatCircle, Exclusion (weighted v w) C.arc (Fintype.card ι) :=
  ⟨exclusion_weighted v hv w hw h1 area area_positive,
    fun C => exclusion_weighted v hv w hw h1 C.arc C.arc_prob_pos⟩

/-- A uniform reading beats N−1 independent marks with chance 1/N. -/
private theorem area_at_pred (hn : 3 ≤ Fintype.card ι) (b : Point) :
    q area b (Fintype.card ι - 1) = 1 / (Fintype.card ι : ℝ) := by
  rw [(area_repeat _ _).1, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]

/-- Lemma 20. Aim all N−1 tests at any maximum of the weight function. -/
theorem greatest_weight_gain (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hn : 3 ≤ Fintype.card ι)
    (i : ι) (hi : ∀ j, w j ≤ w i) :
    q area (v i) (Fintype.card ι - 1) < q (weighted v w) (v i) (Fintype.card ι - 1) := by
  rw [area_at_pred hn]
  exact (greatest_weight v hv w hw hw1 hn i hi).1.trans_lt
    (greatest_weight v hv w hw hw1 hn i hi).2

/-- Theorem 21. The first change on the sphere precedes exclusion. -/
theorem sphere_counts (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hn : 3 ≤ Fintype.card ι) :
    (∃ d, First (weighted v w) area d ∧ 0 < d ∧ d ≤ Fintype.card ι - 1) ∧
    Fintype.card ι - 1 < Fintype.card ι ∧ Exclusion (weighted v w) area (Fintype.card ι) :=
  sphere_comparison v hv w hw hw1 hn area Solid.area_mass area_positive (area_at_pred hn)

/-- Lemma 25. The excess over the sphere in any perpendicular axes. -/
theorem area_squares (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (k : ℕ) (e : Fin 3 → Point) (he : Perpendicular e) :
    q (uniform v) (v i) k - 1 / ((k : ℝ) + 1) =
      (1 / (2 : ℝ) ^ k) *
        ∑ I : Fin k → Option (Fin 3), ((uniform v - area) (score e I)) ^ 2 :=
  vertex_sum_squares v hv i area k Solid.area_mass (fun b => (area_repeat b k).1) e he

/-- Theorem 26. One vertex witnesses every failure of agreement. Roy and Scott give the
equality criterion with a mean over two vertices, a form of the Welch bound. -/
theorem vertex_criterion (v : ι → Point) (hv : Homogeneous v) (i : ι) (k : ℕ) :
    (Agree (uniform v) area k ↔ q (uniform v) (v i) k = 1 / ((k : ℝ) + 1)) ∧
    (¬ Agree (uniform v) area k → 1 / ((k : ℝ) + 1) < q (uniform v) (v i) k) :=
  ⟨one_vertex v hv i area k Solid.area_mass (fun b => (area_repeat b k).1),
    one_vertex_gt v hv i area k Solid.area_mass (fun b => (area_repeat b k).1)⟩

/-- Corollary 27. The probability change has constant magnitude and alternating sign. -/
theorem area_parity (v : ι → Point) (hv : Homogeneous v) (i : ι)
    (k : ℕ) (hd : First (uniform v) area k) :
    let b := v i
    let gap := q (uniform v) b k - 1 / ((k : ℝ) + 1)
    0 < gap ∧ gap = (1 / (2 : ℝ) ^ k) * (uniform v - area) (fun x => height x b ^ k) ∧
    ∀ r : List Bool, r.length = k →
      let bs := r.map (fun a => if a then b else antipode b)
      prob (uniform v) bs - prob area bs = (-1 : ℝ) ^ r.count false * gap :=
  first_parity v hv i area k Solid.area_mass (fun b => (area_repeat b k).1) hd

end FairCoin
