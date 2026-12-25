module

public import FairCoin.Bloch
public import FairCoin.Diagram
public import FairCoin.Comparison
public import FairCoin.Sharp

/-!
# The seven selected statements for *On Euclid, a fair coin, and the five solids*

The principal results are `one_vertex` and `five_solids`. The statements `polygon`
and `sphere` are supporting comparisons, `two_chances` and `edge_order` are
classical background, and `hesse` is a worked example.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

open FairCoin

namespace Challenge.EuclidCoin

/-- Background, Theorem 6. This is Jensen's bounded midpoint theorem on the diameter.
In every direction the two postulates characterize the diameter reading. -/
theorem two_chances (b : Point) (f : ℝ → ℝ) :
    IsTest f ∧ FairChords b f ↔ Set.EqOn f id (Set.Icc 0 1) :=
  test_iff b f

/-- Background, Theorem 11. The classical edge lengths of the five solids. The five
probabilities of no decrease in Euclid's order. -/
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

/-- Supporting comparison, Theorem 21, circle. Both counts for a regular polygon, compared
with its great circle, equal the number of vertices. Agreement on shorter records is the
known design property, and one answer rules out at most one vertex. -/
theorem polygon (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ) :
    First (uniform (C.vertex n α)) C.arc n ∧ Exclusion (uniform (C.vertex n α)) C.arc n :=
  C.polygon_counts n hn α

/-- Supporting comparison, Theorem 21, sphere. For at least three distinct points of positive
weight, some probability changes before any record excludes them all. For five or more
points Roy and Scott's bound on the first change is smaller than the one here. -/
theorem sphere {ι : Type} [Fintype ι] (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hn : 3 ≤ Fintype.card ι) :
    (∃ d, First (weighted v w) area d ∧ 0 < d ∧ d ≤ Fintype.card ι - 1) ∧
    Fintype.card ι - 1 < Fintype.card ι ∧ Exclusion (weighted v w) area (Fintype.card ι) :=
  sphere_counts v hv w hw hw1 hn

/-- Principal result, Theorem 26. At every length a single vertex detects failure, with
positive excess. Roy and Scott's equality criterion, a form of the Welch bound, uses the
mean over two independent vertices. Here symmetry reduces it to one vertex. -/
theorem one_vertex {ι : Type} [Fintype ι] (v : ι → Point) (hv : Homogeneous v) (i : ι) (k : ℕ) :
    (Agree (uniform v) area k ↔ q (uniform v) (v i) k = 1 / ((k : ℝ) + 1)) ∧
    (¬ Agree (uniform v) area k → 1 / ((k : ℝ) + 1) < q (uniform v) (v i) k) :=
  vertex_criterion v hv i k

/-- Principal result, Theorem 30. The two least lengths and the exact excess at every
vertex of each of the five solids. The first change is one more than the known strength
of the solid as a spherical design. -/
theorem five_solids (s : Solid) :
    let μ := uniform s.vertex
    First μ area s.depth ∧ Exclusion μ area s.count ∧
      ∀ i, q μ (s.vertex i) s.depth - q area (s.vertex i) s.depth = s.excess ∧
        q area (s.vertex i) s.depth < q μ (s.vertex i) s.depth :=
  s.comparison

open FairCoin.Qutrit

/-- Worked example, Example 34. Agreement through two tests is the known 2-design property
of the Hesse configuration. At three tests two particular records are evaluated, and the
basis record excludes all nine rays. -/
theorem hesse (B : Frame) :
    (∀ r : Record, r.length ≤ 2 → chance (ensemble B) r = chance haar r) ∧
    (∀ l : Label, repeated (ensemble B) (Qutrit.hesse B l) 2 = 1 / 6 ∧
      repeated haar (Qutrit.hesse B l) 2 = 1 / 6 ∧
      repeated (ensemble B) (Qutrit.hesse B l) 3 = 1 / 8 ∧
      repeated haar (Qutrit.hesse B l) 3 = 1 / 10) ∧
    chance (ensemble B) (basisRecord B) = 0 ∧ chance haar (basisRecord B) = 1 / 60 :=
  ⟨hesse_agree B, hesse_repeated B, hesse_basis B⟩

end Challenge.EuclidCoin
