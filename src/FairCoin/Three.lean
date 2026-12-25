module

public import FairCoin.Hesse

/-!
# Three copies in the basis of the Hesse configuration
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ComplexConjugate

namespace FairCoin.Qutrit.Three

/-- Coordinates in the chosen orthonormal basis and in its third tensor power. -/
abbrev Coord := Fin 3 → ℂ
abbrev Word := Fin 3 × Fin 3 × Fin 3
abbrev Row := Word → ℂ

/-- The three amplitudes in the basis used to specify the nine rays. -/
def coords (B : Frame) (x : UnitVec) : Coord := fun j => B.repr x.val j

/-- Product of three possibly different linear forms. -/
def productRow (u v w : Coord) : Row := fun t => u t.1 * v t.2.1 * w t.2.2

/-- A row stores the coefficients of a complex linear form, including any conjugations. -/
def applyRow (a z : Row) : ℂ := ∑ t, a t * z t

/-- The amplitude on three copies is a cubic. -/
def cubic (a : Row) (x : Coord) : ℂ := applyRow a (productRow x x x)

/-- The diagonal coefficient at the first basis vector. -/
def diagonal (a : Row) : ℂ := a (0,0,0)

/-- The coefficient of the square-free monomial. -/
def mixed (a : Row) : ℂ :=
  a (0,1,2) + a (1,2,0) + a (2,0,1) + a (0,2,1) + a (1,0,2) + a (2,1,0)

/-- The same six coordinates with alternating signs. -/
def alternating (a : Row) : ℂ :=
  a (0,1,2) + a (1,2,0) + a (2,0,1) - a (0,2,1) - a (1,0,2) - a (2,1,0)

/-- The two cubics spanning the pencil through the Hesse points. -/
def sumCubes (x : Coord) : ℂ := x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3
def xyz (x : Coord) : ℂ := x 0 * x 1 * x 2

/-- The cubic belongs to the span of the two displayed forms. -/
def InPencil (a : Row) : Prop :=
  ∀ x : Coord, cubic a x = diagonal a * sumCubes x + mixed a * xyz x

/-- The contribution predicted by the two coefficients. -/
def weight (a : Row) : ℝ :=
  3 * Complex.normSq (diagonal a) / 10 + Complex.normSq (mixed a) / 60

/-- An accepting outcome with n scalar amplitudes, specified in the product basis of the
three copies.
The inequality is imposed on every input vector, including entangled vectors. -/
def IsEffect {n : ℕ} (T : Fin n → Row) : Prop :=
  ∀ z : Row, ∑ i, Complex.normSq (applyRow (T i) z) ≤ ∑ t, Complex.normSq (z t)

/-- A separable effect is a sum of positive rank-one product effects. -/
def Separable {n : ℕ} (T : Fin n → Row) : Prop :=
  ∀ i, ∃ u v w : Coord, T i = productRow u v w

/-- Each row vanishes at the nine Hesse inputs, so this outcome is impossible on them. -/
def Excludes {n : ℕ} (B : Frame) (T : Fin n → Row) : Prop :=
  ∀ i l, cubic (T i) (coords B (hesse B l)) = 0

/-- Acceptance probability on three copies of a uniform pure qutrit. -/
def success {n : ℕ} (B : Frame) (T : Fin n → Row) : ℝ :=
  ∫ x, ∑ i, Complex.normSq (cubic (T i) (coords B x)) ∂haar

/-- The six possible orders of three different basis outcomes. -/
def orders : Fin 6 → Word :=
  ![(0,1,2), (1,2,0), (2,0,1), (0,2,1), (1,0,2), (2,1,0)]

/-- Measure in the same basis on every copy and accept precisely the six orders. -/
def separate (i : Fin 6) : Row := fun t => if t = orders i then 1 else 0

/-- Accept the normalized sum of the three constant words or the normalized sum of
the six distinct-letter words. The two rows are real and orthonormal. -/
def joint (i : Fin 2) : Row := fun t =>
  if i = 0 then
    if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then ((Real.sqrt 3 : ℂ)⁻¹) else 0
  else if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 then ((Real.sqrt 6 : ℂ)⁻¹) else 0

end FairCoin.Qutrit.Three
