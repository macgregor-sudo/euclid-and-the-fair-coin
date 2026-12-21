module

public import FairCoin.Bloch
public import FairCoin.Diagram
public import FairCoin.Comparison
public import FairCoin.Sharp

/-!
# The seven comparisons for *On Euclid, a fair coin, and the five solids*
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

open FairCoin

namespace Challenge.EuclidCoin

/-- Theorem 6. In every direction the two postulates characterize the diameter reading. -/
theorem two_chances (b : Point) (f : ℝ → ℝ) :
    IsTest f ∧ FairChords b f ↔ Set.EqOn f id (Set.Icc 0 1) :=
  test_iff b f

/-- Theorem 11. The five probabilities of no decrease in Euclid's order. -/
theorem edge_order :
    (∀ s : Solid, (∀ i, ∃ j, s.Edge i j) ∧ ∀ i j, s.Edge i j →
      1 - yes (s.vertex i) (s.vertex j) = s.refusal ∧
      (chord (s.vertex i).val (s.vertex j).val / 2) ^ 2 = s.refusal) ∧
    Solid.tetra.refusal > Solid.octa.refusal ∧ Solid.octa.refusal > Solid.cube.refusal ∧
    Solid.cube.refusal > Solid.icosa.refusal ∧ Solid.icosa.refusal > Solid.dodeca.refusal := by
  refine ⟨fun s => ⟨s.edge_reading.1, fun i j h => (s.edge_reading.2 i j).2 h⟩, ?_⟩
  have h := Solid.Diagram.first_comparison _ _ GreatCircle.equator.perp
  obtain ⟨h₁, h₂, h₃, h₄, e₁, e₂, e₃, e₄, e₅⟩ := h
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Theorem 21. Both counts for a regular polygon equal the number of vertices. -/
theorem polygon (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ) :
    First (uniform (C.vertex n α)) C.arc n ∧ Exclusion (uniform (C.vertex n α)) C.arc n :=
  C.polygon_counts n hn α

/-- Theorem 21. For the sphere a change is detectable before exclusion. -/
theorem sphere {ι : Type} [Fintype ι] (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hn : 3 ≤ Fintype.card ι) :
    (∃ d, First (weighted v w) area d ∧ 0 < d ∧ d ≤ Fintype.card ι - 1) ∧
    Fintype.card ι - 1 < Fintype.card ι ∧ Exclusion (weighted v w) area (Fintype.card ι) :=
  sphere_counts v hv w hw hw1 hn

/-- Theorem 26. At every length a single vertex detects failure, with positive excess. -/
theorem one_vertex {ι : Type} [Fintype ι] (v : ι → Point) (hv : Homogeneous v) (i : ι) (k : ℕ) :
    (Agree (uniform v) area k ↔ q (uniform v) (v i) k = 1 / ((k : ℝ) + 1)) ∧
    (¬ Agree (uniform v) area k → 1 / ((k : ℝ) + 1) < q (uniform v) (v i) k) :=
  vertex_criterion v hv i k

/-- Theorem 30. The two least lengths and the exact gain at every vertex. -/
theorem five_solids (s : Solid) :
    let μ := uniform s.vertex
    First μ area s.depth ∧ Exclusion μ area s.count ∧
      ∀ i, q μ (s.vertex i) s.depth - q area (s.vertex i) s.depth = s.excess ∧
        q area (s.vertex i) s.depth < q μ (s.vertex i) s.depth :=
  s.comparison

open FairCoin.Qutrit

/-- Example 34. All shorter records agree. The basis record excludes all nine rays. -/
theorem hesse (B : Frame) :
    (∀ r : Record, r.length ≤ 2 → chance (ensemble B) r = chance haar r) ∧
    (∀ l : Label, repeated (ensemble B) (Qutrit.hesse B l) 2 = 1 / 6 ∧
      repeated haar (Qutrit.hesse B l) 2 = 1 / 6 ∧
      repeated (ensemble B) (Qutrit.hesse B l) 3 = 1 / 8 ∧
      repeated haar (Qutrit.hesse B l) 3 = 1 / 10) ∧
    chance (ensemble B) (basisRecord B) = 0 ∧ chance haar (basisRecord B) = 1 / 60 :=
  ⟨hesse_agree B, hesse_repeated B, hesse_basis B⟩

end Challenge.EuclidCoin
