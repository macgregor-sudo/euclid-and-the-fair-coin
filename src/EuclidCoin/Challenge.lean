module

public import Mathlib

/-!
# The sphere and the two counts

Each entry of a list specifies a direction and the prescribed answer, with
the opposite direction used for no. Conditioning on just one draw places
the product of chances inside the average.

Statement numbers here run from 1 to 35 through all numbered statements of the
paper in order. Theorem 26, for example, is printed as Theorem 6.4. The file
docs/PAPER-COVERAGE.tsv lists all 35.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin

/-- Orthonormal coordinates about the centre of the sphere (Construction 1). -/
abbrev Vec := Fin 3 → ℝ

/-- The Euclidean scalar product in the three axes of Construction 24. -/
def dot (x y : Vec) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Points on the sphere of radius one. -/
abbrev Point := {x : Vec // dot x x = 1}

/-- The signed height of a point towards the pole of a test. -/
def height (x b : Point) : ℝ := dot x.val b.val

/-- The reading from the opposite pole in units of the diameter (Construction 1).
Theorem 6 identifies it with the chance of yes. -/
def yes (x b : Point) : ℝ := (1 + height x b) / 2

/-- A test with axial symmetry, bounded chances and certain answers at the ends (Postulate 3). -/
def IsTest (f : ℝ → ℝ) : Prop :=
  Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1

/-- Postulate 4 compares the two coin tosses when the chords have the same midpoint. -/
def FairChords (b : Point) (f : ℝ → ℝ) : Prop :=
  ∀ x y c d : Point, x.val + y.val = c.val + d.val →
    (f (yes x b) + f (yes y b)) / 2 = (f (yes c b) + f (yes d b)) / 2

/-- Expectations act linearly. Only integrable observables are evaluated for a measure. -/
abbrev Law := (Point → ℝ) →ₗ[ℝ] ℝ

/-- The mean, over one draw of the point, of the product of the chances given that
point (Postulate 12). A no at a pole is a yes at its antipode, the opposite point. -/
def prob (μ : Law) (bs : List Point) : ℝ := μ (fun x => (bs.map (yes x)).prod)

/-- Repeated yes at one pole, with the draw held fixed. -/
def q (μ : Law) (b : Point) (k : ℕ) : ℝ := μ (fun x => yes x b ^ k)

/-- The two sources give the same probabilities in every direction at length k. -/
def Agree (μ ν : Law) (k : ℕ) : Prop :=
  ∀ bs : List Point, bs.length = k → prob μ bs = prob ν bs

/-- The first length at which some record changes probability (Definition 16). -/
def First (μ ν : Law) (k : ℕ) : Prop := IsLeast {n | ¬ Agree μ ν n} k

/-- The first length admitting a record possible only for the second source (Definition 16). -/
def Exclusion (μ ν : Law) (k : ℕ) : Prop :=
  IsLeast {n | ∃ bs : List Point, bs.length = n ∧ prob μ bs = 0 ∧ 0 < prob ν bs} k

/-- The weighted sum of the values of a function at the indicated points. -/
def weighted {ι : Type} [Fintype ι] (v : ι → Point) (w : ι → ℝ) : Law :=
  ∑ i, w i • LinearMap.proj (v i)

/-- The average with equal weights. The results use inhabited index types. -/
def uniform {ι : Type} [Fintype ι] (v : ι → Point) : Law :=
  weighted v (fun _ => (Fintype.card ι : ℝ)⁻¹)

/-- Transitivity by permutations preserving scalar products. The rotations of
Definition 23 give such permutations. Reflections are allowed here as well. -/
def Homogeneous {ι : Type} (v : ι → Point) : Prop :=
  ∀ i j : ι, ∃ σ : Equiv.Perm ι, σ i = j ∧
    ∀ a b : ι, height (v (σ a)) (v (σ b)) = height (v a) (v b)

/-- The opposite end of the diameter (Construction 1). -/
def antipode (x : Point) : Point :=
  ⟨-x.val, by simpa [dot] using x.property⟩

/-- Radial projection. The default at zero is excluded for every solid vertex. -/
def normalize (v : Vec) : Point :=
  if h : 0 < dot v v then
    ⟨(Real.sqrt (dot v v))⁻¹ • v, by
      have scale (r : ℝ) : dot (r • v) (r • v) = r ^ 2 * dot v v := by
        simp only [dot, Pi.smul_apply, smul_eq_mul]
        ring
      rw [scale, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']⟩
  else ⟨![1, 0, 0], by norm_num [dot]⟩

section Integral
variable {α : Type} [MeasurableSpace α]

/-- The domain on which integration is linear. -/
def integrands (μ : Measure α) : Submodule ℝ (α → ℝ) where
  carrier := {f | Integrable f μ}
  add_mem' := fun ha hb => Integrable.add ha hb
  zero_mem' := integrable_zero α ℝ μ
  smul_mem' := fun c _ hf => Integrable.smul c hf

/-- Integration on its natural domain. -/
def expectation (μ : Measure α) : integrands μ →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂μ
  map_add' f g := integral_add (show Integrable f.val μ from f.property)
    (show Integrable g.val μ from g.property)
  map_smul' c f := integral_smul c f.val

/-- A linear extension lets finite expansions use the ordinary algebra of functions.
Only values on integrable functions enter the probabilities. -/
def lawOf (μ : Measure α) : (α → ℝ) →ₗ[ℝ] ℝ :=
  (expectation μ).exists_extend.choose

end Integral

/-- Construction 1. Length for points in space, including feet on the diameter. -/
def chord (x y : Vec) : ℝ := Real.sqrt (dot (x - y) (x - y))

/-- Construction 1. The perpendicular foot on the axis of the test. -/
def foot (x : Vec) (b : Point) : Vec := dot x b.val • b.val

section AreaSource
open Metric Set
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The unit sphere with the area measure obtained from polar decomposition,
divided by its total mass. Propositions 14 and 32. -/
def sphereProb : Measure (sphere (0 : E) 1) :=
  let σ := (volume : Measure E).toSphere
  (σ univ)⁻¹ • σ

end AreaSource

section Source
open Metric Set
/-- Cartesian coordinates of a Euclidean unit vector (Construction 1). -/
def spherePoint (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Point :=
  ⟨x.val.ofLp, by
    have hx := EuclideanSpace.real_norm_sq_eq x.val
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow, Fin.sum_univ_three] at hx
    simpa only [dot, pow_two] using hx.symm⟩

/-- The uniform sphere for Proposition 14. -/
def surface : Measure Point :=
  (sphereProb (EuclideanSpace ℝ (Fin 3))).map spherePoint

/-- Integration for the uniform source U of Definition 16. -/
def area : Law := lawOf surface

end Source

section Circles
open Real
/-- Lemma 19. A marked great circle has a reference radius and a perpendicular radius. -/
structure GreatCircle where
  u : Point
  v : Point
  perp : height u v = 0

namespace GreatCircle

/-- Lemma 19. The angle runs in radians from the reference radius. -/
def point (C : GreatCircle) (θ : ℝ) : Point :=
  ⟨cos θ • C.u.val + sin θ • C.v.val, by
    have hu := C.u.property
    have hv := C.v.property
    have huv := C.perp
    simp only [height, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv huv ⊢
    linear_combination
      cos θ ^ 2 * hu + sin θ ^ 2 * hv + 2 * cos θ * sin θ * huv + Real.sin_sq_add_cos_sq θ⟩

/-- Lemma 19. The starting angle is independent of the reference radius. -/
def angle (n : ℕ) (α : ℝ) (i : Fin n) : ℝ :=
  α + (i.val : ℝ) * (2 * π / n)

/-- Lemma 19. The vertices in positive circular order, starting at angle α. -/
def vertex (C : GreatCircle) (n : ℕ) (α : ℝ) (i : Fin n) : Point :=
  C.point (angle n α i)

/-- Definition 16. Arc length on the unit circle uses one full turn of the angular parameter. -/
def arcMeasure (C : GreatCircle) : Measure Point :=
  ENNReal.ofReal ((2 * π)⁻¹) •
    Measure.map C.point (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))

/-- Theorem 21. Expectations for the point drawn uniformly by arc length. -/
def arc (C : GreatCircle) : Law := lawOf C.arcMeasure

end GreatCircle
end Circles

/-- The five solids, in the order used in Constructions 8 and 9. -/
inductive Solid where
  | tetra | octa | cube | icosa | dodeca
  deriving DecidableEq

namespace Solid

/-- Proposition 28. The number of vertex labels. -/
def count : Solid → ℕ
  | tetra => 4
  | octa => 6
  | cube => 8
  | icosa => 12
  | dodeca => 20

section Coordinates
variable {R : Type} [Ring R]

/-- Example 22. Alternate vertices of the cube with coordinates of magnitude two. -/
def alternate : Fin 4 → Fin 3 → R :=
  ![![2,2,2], ![2,-2,-2], ![-2,2,-2], ![-2,-2,2]]

/-- Proposition 28. The four sign choices at each cyclic permutation of (0,a,b). -/
def cyclic (a b : R) : Fin 12 → Fin 3 → R :=
  ![![0,a,b], ![0,-a,b], ![0,a,-b], ![0,-a,-b],
    ![b,0,a], ![b,0,-a], ![-b,0,a], ![-b,0,-a],
    ![a,b,0], ![-a,b,0], ![a,-b,0], ![-a,-b,0]]

/-- Proposition 28. Unnormalized coordinates with t = √5. Doubling clears halves. -/
def raw (t : R) : (s : Solid) → Fin s.count → Fin 3 → R
  | tetra => alternate
  | octa => ![![2,0,0], ![-2,0,0], ![0,2,0], ![0,-2,0], ![0,0,2], ![0,0,-2]]
  | cube => Fin.append alternate (-alternate)
  | icosa => cyclic (t + 1) 2
  | dodeca => Fin.append (Fin.append alternate (-alternate)) (cyclic (t - 1) (t + 1))

end Coordinates

/-- Proposition 28. Vertices on the unit sphere. -/
def vertex (s : Solid) (i : Fin s.count) : Point := normalize (raw (Real.sqrt 5) s i)

/-- Constructions 8 and 9. An edge joins nearest distinct vertices. -/
def Edge (s : Solid) (i j : Fin s.count) : Prop :=
  i ≠ j ∧ ∀ k, i ≠ k →
    chord (vertex s i).val (vertex s j).val ≤ chord (vertex s i).val (vertex s k).val

/-- Theorem 11. Chance of no with the point at one end of an edge and the test at the other. -/
def refusal : Solid → ℝ
  | tetra => 2/3
  | octa => 1/2
  | cube => 1/3
  | icosa => (5 - Real.sqrt 5)/10
  | dodeca => (3 - Real.sqrt 5)/6

/-- The first power of the height whose mean differs between solid and sphere (Proposition 29). -/
def depth : Solid → ℕ
  | tetra => 3
  | octa | cube => 4
  | icosa | dodeca => 6

/-- Theorem 30. Excess in the all-yes probability at the first change. -/
def excess : Solid → ℝ
  | tetra => 1/36
  | octa => 1/120
  | cube => 1/270
  | icosa => 1/2100
  | dodeca => 1/6804

end Solid

namespace Qutrit
open MeasureTheory Set
open scoped ENNReal Kronecker Matrix Matrix.Norms.Elementwise ComplexConjugate

/-- Section 8. Three complex amplitudes with the Hermitian norm. -/
abbrev E := EuclideanSpace ℂ (Fin 3)

/-- Section 8. A normalized representative of a pure state or a test direction. -/
abbrev UnitVec := Metric.sphere (0 : E) 1

/-- Section 8. Ordered choices of unit vectors on the three orthogonal basis rays. -/
abbrev Frame := OrthonormalBasis (Fin 3) ℂ E

/-- Section 8. The unit representative of basis ray i. -/
def axis (B : Frame) (i : Fin 3) : UnitVec := ⟨B i, mem_sphere_zero_iff_norm.mpr (B.norm_eq_one i)⟩

/-- Section 8. Born transition probability on unit representatives. -/
def born (x b : UnitVec) : ℝ := ‖inner ℂ b.val x.val‖ ^ 2

/-- Section 8. The three populations, that is, the probabilities of the three outcomes,
in the orthonormal basis B. -/
def pop (B : Frame) (x : UnitVec) (i : Fin 3) : ℝ := born x (axis B i)

/-- Section 8. A test record specifies a direction and the answer, true for yes. -/
abbrev Record := List (UnitVec × Bool)

/-- Section 8. A no answer uses the rank-two complement of the test projector. -/
def factor (x : UnitVec) (t : UnitVec × Bool) : ℝ :=
  if t.2 then born x t.1 else 1 - born x t.1

/-- Section 8. A common random state is chosen once for all the copies. -/
def chance (μ : Measure UnitVec) (r : Record) : ℝ :=
  ∫ x, (r.map (factor x)).prod ∂μ

/-- Proposition 32. Repeated yes at a fixed ray. -/
def repeated (μ : Measure UnitVec) (b : UnitVec) (k : ℕ) : ℝ :=
  ∫ x, born x b ^ k ∂μ

/-- Proposition 32. Yes answers, in order, at the three rays of the orthonormal basis B. -/
def basisRecord (B : Frame) : Record :=
  [(axis B 0, true), (axis B 1, true), (axis B 2, true)]

/-- Proposition 32. Normalized sphere area for complex unit vectors. -/
abbrev haar : Measure UnitVec := sphereProb E

/-- Construction 33. Positive imaginary primitive cube root of unity. -/
def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Construction 33. First index is the missing basis direction, second is the phase. -/
abbrev Label := Fin 3 × Fin 3

/-- Construction 33. The normalized cyclic differences in the stated basis. -/
def hesse (B : Frame) (l : Label) : UnitVec :=
  ⟨(Real.sqrt 2 : ℂ)⁻¹ • (B (l.1 + 1) - omega ^ l.2.val • B (l.1 + 2)), by
    have hw2 : ‖omega‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [omega]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hw : ‖omega‖ = 1 := by nlinarith [norm_nonneg omega]
    have hne : l.1 + 1 ≠ l.1 + 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (add_left_cancel h)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : ‖B (l.1 + 1) - omega ^ l.2.val • B (l.1 + 2)‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, B.orthonormal.inner_eq_zero hne,
        norm_smul, norm_pow, hw, B.norm_eq_one, B.norm_eq_one]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (B (l.1 + 1) - omega ^ l.2.val • B (l.1 + 2))),
      hsq, inv_mul_cancel₀ (by positivity)]⟩

/-- Construction 33. Equal mass at the nine Hesse representatives. -/
def ensemble (B : Frame) : Measure UnitVec :=
  (9 : ℝ≥0∞)⁻¹ • ∑ l : Label, Measure.dirac (hesse B l)

end Qutrit

end FairCoin

open FairCoin

namespace Challenge.EuclidCoin

/-!
## The seven statements

The principal results are `one_vertex`, which decides agreement from one vertex, and
`five_solids`, which gives the first change, the excess and exclusion for the five
solids. The statements `polygon` and `sphere` are supporting comparisons of the two
counts. The statements `two_chances` (Jensen's bounded midpoint theorem) and
`edge_order` (the classical edge lengths of the five solids) are background, and
`hesse` is a worked example on a known projective 2-design.
-/

/-- Background, Theorem 6. This is Jensen's bounded midpoint theorem on the diameter.
In every direction the two postulates characterize the diameter reading. -/
theorem two_chances (b : Point) (f : ℝ → ℝ) :
    IsTest f ∧ FairChords b f ↔ Set.EqOn f id (Set.Icc 0 1) := by sorry

/-- Background, Theorem 11. The classical edge lengths of the five solids. The five
probabilities of no decrease in Euclid's order. -/
theorem edge_order :
    (∀ s : Solid, (∀ i, ∃ j, s.Edge i j) ∧ ∀ i j, s.Edge i j →
      1 - yes (s.vertex i) (s.vertex j) = s.refusal ∧
      (chord (s.vertex i).val (s.vertex j).val / 2) ^ 2 = s.refusal) ∧
    Solid.tetra.refusal > Solid.octa.refusal ∧ Solid.octa.refusal > Solid.cube.refusal ∧
    Solid.cube.refusal > Solid.icosa.refusal ∧ Solid.icosa.refusal > Solid.dodeca.refusal := by sorry

/-- Supporting comparison, Theorem 21, circle. Both counts for a regular polygon, compared
with its great circle, equal the number of vertices. Agreement on shorter records is the
known design property, and one answer rules out at most one vertex. -/
theorem polygon (C : GreatCircle) (n : ℕ) (hn : 3 ≤ n) (α : ℝ) :
    First (uniform (C.vertex n α)) C.arc n ∧ Exclusion (uniform (C.vertex n α)) C.arc n := by sorry

/-- Supporting comparison, Theorem 21, sphere. For at least three distinct points of positive
weight, some probability changes before any record excludes them all. For five or more
points Roy and Scott's bound on the first change is smaller than the one here. -/
theorem sphere {ι : Type} [Fintype ι] (v : ι → Point) (hv : Function.Injective v)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hn : 3 ≤ Fintype.card ι) :
    (∃ d, First (weighted v w) area d ∧ 0 < d ∧ d ≤ Fintype.card ι - 1) ∧
    Fintype.card ι - 1 < Fintype.card ι ∧ Exclusion (weighted v w) area (Fintype.card ι) := by sorry

/-- Principal result, Theorem 26. At every length a single vertex detects failure, with
positive excess. Roy and Scott's equality criterion, a form of the Welch bound, uses the
mean over two independent vertices. Here symmetry reduces it to one vertex. -/
theorem one_vertex {ι : Type} [Fintype ι] (v : ι → Point) (hv : Homogeneous v) (i : ι) (k : ℕ) :
    (Agree (uniform v) area k ↔ q (uniform v) (v i) k = 1 / ((k : ℝ) + 1)) ∧
    (¬ Agree (uniform v) area k → 1 / ((k : ℝ) + 1) < q (uniform v) (v i) k) := by sorry

/-- Principal result, Theorem 30. The two least lengths and the exact excess at every
vertex of each of the five solids. The first change is one more than the known strength
of the solid as a spherical design. -/
theorem five_solids (s : Solid) :
    let μ := uniform s.vertex
    First μ area s.depth ∧ Exclusion μ area s.count ∧
      ∀ i, q μ (s.vertex i) s.depth - q area (s.vertex i) s.depth = s.excess ∧
        q area (s.vertex i) s.depth < q μ (s.vertex i) s.depth := by sorry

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
    chance (ensemble B) (basisRecord B) = 0 ∧ chance haar (basisRecord B) = 1 / 60 := by sorry

end Challenge.EuclidCoin
