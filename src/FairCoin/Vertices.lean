module

public import FairCoin.Chords

/-!
# Coordinates, rotations and supporting faces of the five solids
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix

namespace FairCoin.Solid

/-- Proposition 28. The sum of an arbitrary function over the levels, with multiplicity. -/
def row (s : Solid) (f : ℝ → ℝ) : ℝ :=
  let t := Real.sqrt 5
  match s with
  | tetra => f 1 + 3 * f (-1/3)
  | octa => f 1 + 4 * f 0 + f (-1)
  | cube => f 1 + 3 * (f (1/3) + f (-1/3)) + f (-1)
  | icosa => f 1 + 5 * (f (1/t) + f (-1/t)) + f (-1)
  | dodeca => f 1 + 3 * (f (t/3) + f (-t/3)) + 6 * (f (1/3) + f (-1/3)) + f (-1)

/-- Quadratic integers in the doubled coordinate lists. -/
abbrev Quadratic := Zsqrtd 5

local notation "τ" => Real.sqrt 5

private theorem sqrt_five_sq : τ * τ = 5 := by
  simpa only [pow_two] using Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- The positive square root of five lies between two and three. -/
theorem sqrt_five_bounds : 2 < τ ∧ τ < 3 := by
  have hn := Real.sqrt_nonneg (5 : ℝ)
  constructor <;> nlinarith [sqrt_five_sq]

/-- Evaluate a quadratic integer at the positive square root of five. -/
def toReal : Quadratic →+* ℝ :=
  Zsqrtd.lift ⟨τ, by exact_mod_cast sqrt_five_sq⟩

/-- Evaluate the two integer coefficients of a quadratic integer. -/
theorem toReal_pair (a b : ℤ) : toReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * τ := rfl

@[local simp] private theorem toReal_root : toReal Zsqrtd.sqrtd = τ := by
  norm_num [Zsqrtd.sqrtd, toReal_pair]

/-- The raw coordinates over the quadratic integers (raw: before division by the length
of the vector). -/
def exactRaw (s : Solid) : Fin s.count → Fin 3 → Quadratic :=
  raw Zsqrtd.sqrtd s

/-- Evaluation sends each exact coordinate vector to the corresponding real one. -/
theorem toReal_raw (s : Solid) (i : Fin s.count) :
    toReal ∘ exactRaw s i = raw τ s i := by
  have hplus : toReal ((Zsqrtd.sqrtd : Quadratic) + 1) = τ + 1 := by
    rw [toReal.map_add, toReal_root, toReal.map_one]
  have hsub : toReal ((Zsqrtd.sqrtd : Quadratic) - 1) = τ - 1 := by
    rw [toReal.map_sub, toReal_root, toReal.map_one]
  have htwo : toReal 2 = 2 := map_ofNat toReal 2
  have hAlt (j : Fin 4) : toReal ∘ alternate j = alternate j := by
    funext a
    fin_cases j <;> fin_cases a <;> simp [alternate, map_ofNat]
  have hCyclic (x y : Quadratic) (j : Fin 12) :
      toReal ∘ cyclic x y j = cyclic (toReal x) (toReal y) j := by
    funext a
    fin_cases j <;> fin_cases a <;> simp [cyclic]
  have hCube (j : Fin 8) :
      toReal ∘ Fin.append alternate (-alternate) j = Fin.append alternate (-alternate) j := by
    refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) j
    · simpa using hAlt k
    · funext a
      simp only [Function.comp_apply, Fin.append_right, Pi.neg_apply, toReal.map_neg]
      exact congrArg Neg.neg (congrFun (hAlt k) a)
  cases s with
  | tetra => exact hAlt i
  | octa =>
    change Fin 6 at i
    funext a
    fin_cases i <;> fin_cases a <;> simp [exactRaw, raw, map_ofNat]
  | cube => exact hCube i
  | icosa =>
    change toReal ∘ cyclic (Zsqrtd.sqrtd + 1) 2 i = cyclic (τ + 1) 2 i
    rw [← hplus, ← htwo]
    exact hCyclic _ _ _
  | dodeca =>
    refine Fin.addCases (m := 8) (n := 12) (fun k => ?_) (fun k => ?_) i
    · simpa [exactRaw, raw] using hCube k
    · simp only [exactRaw, raw, Fin.append_right]
      rw [← hsub, ← hplus]
      exact hCyclic _ _ _

/-- The scalar product over the quadratic integers. -/
def exactDot (x y : Fin 3 → Quadratic) : Quadratic :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Evaluation commutes with the scalar product. -/
theorem toReal_dot (x y : Fin 3 → Quadratic) :
    toReal (exactDot x y) = dot (toReal ∘ x) (toReal ∘ y) := by
  simp [dot, exactDot]

private def exactNormSq : Solid → Quadratic
  | tetra | cube | dodeca => 12
  | octa => 4
  | icosa => ⟨10, 2⟩

/-- The squared norm of every raw vertex of the solid. -/
def rawNormSq : Solid → ℝ
  | tetra | cube | dodeca => 12
  | octa => 4
  | icosa => 10 + 2 * Real.sqrt 5

private theorem exact_raw_norm (s : Solid) :
    ∀ i, exactDot (exactRaw s i) (exactRaw s i) = exactNormSq s := by
  cases s <;> decide

private theorem toReal_norm (s : Solid) : toReal (exactNormSq s) = rawNormSq s := by
  cases s <;> norm_num [exactNormSq, rawNormSq, toReal_pair, map_ofNat]

/-- Every raw vertex of a fixed solid has the same squared norm. -/
theorem raw_norm (s : Solid) (i : Fin s.count) :
    dot (raw τ s i) (raw τ s i) = rawNormSq s := by
  rw [← toReal_raw s i, ← toReal_dot, exact_raw_norm, toReal_norm]

private theorem rawNormSq_pos (s : Solid) : 0 < rawNormSq s := by
  cases s <;> unfold rawNormSq <;> positivity

/-- Proposition 28. The fallback of normalize is never used. -/
theorem raw_pos (s : Solid) (i : Fin s.count) :
    0 < dot (raw (Real.sqrt 5) s i) (raw (Real.sqrt 5) s i) := by
  rw [raw_norm]
  exact rawNormSq_pos s

/-- Normalization scales a raw vertex by the reciprocal of its norm. -/
theorem vertex_val (s : Solid) (i : Fin s.count) :
    (vertex s i).val = (Real.sqrt (rawNormSq s))⁻¹ • raw τ s i := by
  rw [vertex, normalize_val (raw_pos s i), raw_norm]

/-- A height is the raw scalar product divided by the common squared norm. -/
theorem height_eq_raw_dot (s : Solid) (i j : Fin s.count) :
    height (vertex s i) (vertex s j) =
    dot (raw (Real.sqrt 5) s i) (raw (Real.sqrt 5) s j) / rawNormSq s := by
  rw [height, vertex_val, vertex_val]
  have hscale (c : ℝ) (x y : Vec) : dot (c • x) (c • y) = c ^ 2 * dot x y := by
    simp only [dot, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hscale, inv_pow, Real.sq_sqrt (rawNormSq_pos s).le, div_eq_inv_mul]


/-- An orthogonal matrix preserves the scalar product. -/
theorem dot_mulVec_of_transpose_mul_self (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.transpose * M = 1) (x y : Vec) :
    dot (M.mulVec x) (M.mulVec y) = dot x y := by
  have h (v w : Vec) : dot v w = v ⬝ᵥ w := by
    simp [dot, dotProduct, Fin.sum_univ_three]
  rw [h, h, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  exact dotProduct_comm _ _

private structure VertexRotation (s : Solid) where
  matrix : Matrix (Fin 3) (Fin 3) ℝ
  perm : Equiv.Perm (Fin s.count)
  orthogonal : matrix.transpose * matrix = 1
  proper : matrix.det = 1
  acts : ∀ a, matrix.mulVec (vertex s a).val = (vertex s (perm a)).val

private def VertexRotation.refl (s : Solid) : VertexRotation s where
  matrix := 1
  perm := Equiv.refl _
  orthogonal := by simp
  proper := Matrix.det_one
  acts := by simp

private def VertexRotation.trans {s : Solid} (A B : VertexRotation s) : VertexRotation s where
  matrix := B.matrix * A.matrix
  perm := A.perm.trans B.perm
  orthogonal := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.matrix.transpose,
      B.orthogonal, Matrix.one_mul, A.orthogonal]
  proper := by rw [Matrix.det_mul, A.proper, B.proper, one_mul]
  acts a := by rw [← Matrix.mulVec_mulVec, A.acts, B.acts, Equiv.trans_apply]

private def VertexRotation.symm {s : Solid} (A : VertexRotation s) : VertexRotation s where
  matrix := A.matrix.transpose
  perm := A.perm.symm
  orthogonal := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp A.orthogonal
  proper := by rw [Matrix.det_transpose, A.proper]
  acts a := by
    have ha := A.acts (A.perm.symm a)
    rw [A.perm.apply_symm_apply] at ha
    rw [← ha, Matrix.mulVec_mulVec, A.orthogonal, Matrix.one_mulVec]

private abbrev ExactMatrix := Matrix (Fin 3) (Fin 3) Quadratic

private def rollMatrix : ExactMatrix := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
private def flipMatrix : ExactMatrix := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
private def quarterMatrix : ExactMatrix := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- Eight times the half-turn about the axis w, where w · w = 16. -/
private def halfMatrix : ExactMatrix :=
  let w : Fin 3 → Quadratic := ![⟨-1, 1⟩, 2, ⟨1, 1⟩]
  Matrix.of (fun i j => w i * w j) - (8 : Quadratic) • (1 : ExactMatrix)

private def generatorMatrix (s : Solid) (k : Fin 3) : ExactMatrix :=
  ![rollMatrix, flipMatrix, match s with
    | cube => quarterMatrix
    | dodeca => halfMatrix
    | _ => rollMatrix] k

private def generatorDenom (s : Solid) (k : Fin 3) : ℕ :=
  ![1, 1, match s with
    | dodeca => 8
    | _ => 1] k

private theorem generatorDenom_ne_zero (s : Solid) (k : Fin 3) : generatorDenom s k ≠ 0 := by
  cases s <;> fin_cases k <;> decide

-- Each row records the permutation induced by a generator on the doubled coordinates.
private def generatorLabels : (s : Solid) → Fin 3 → Fin s.count → Fin s.count
  | tetra => show Fin 3 → Fin 4 → Fin 4 from ![![0,2,3,1], ![3,2,1,0], ![0,2,3,1]]
  | octa => show Fin 3 → Fin 6 → Fin 6 from ![![2,3,4,5,0,1], ![1,0,3,2,4,5], ![2,3,4,5,0,1]]
  | cube => show Fin 3 → Fin 8 → Fin 8 from ![![0,2,3,1,4,6,7,5], ![3,2,1,0,7,6,5,4], ![5,7,4,6,1,3,0,2]]
  | icosa => show Fin 3 → Fin 12 → Fin 12 from ![![4,5,6,7,8,9,10,11,0,1,2,3], ![1,0,3,2,6,7,4,5,11,10,9,8],
      ![4,5,6,7,8,9,10,11,0,1,2,3]]
  | dodeca => show Fin 3 → Fin 20 → Fin 20 from ![![0,2,3,1,4,6,7,5,12,13,14,15,16,17,18,19,8,9,10,11],
      ![3,2,1,0,7,6,5,4,9,8,11,10,14,15,12,13,19,18,17,16],
      ![8,15,18,7,11,12,17,3,0,16,19,4,5,14,13,1,9,6,2,10]]

private theorem generatorLabels_injective (s : Solid) (k : Fin 3) :
    Function.Injective (generatorLabels s k) := by
  have h : ∀ a b, generatorLabels s k a = generatorLabels s k b → a = b := by
    cases s <;> fin_cases k <;> decide
  exact fun {a b} => h a b

private theorem generator_acts (s : Solid) (k : Fin 3) :
    ∀ a j, ((generatorMatrix s k).mulVec (exactRaw s a)) j =
      (generatorDenom s k : Quadratic) * exactRaw s (generatorLabels s k a) j := by
  cases s <;> fin_cases k <;> decide

private theorem generator_orthogonal (s : Solid) (k : Fin 3) :
    (generatorMatrix s k).transpose * generatorMatrix s k =
      ((generatorDenom s k : Quadratic)^2) • (1 : ExactMatrix) := by
  have h : ∀ i j, ((generatorMatrix s k).transpose * generatorMatrix s k) i j =
      (((generatorDenom s k : Quadratic)^2) • (1 : ExactMatrix)) i j := by
    cases s <;> fin_cases k <;> decide
  exact Matrix.ext h

private theorem generator_det (s : Solid) (k : Fin 3) :
    (generatorMatrix s k).det = (generatorDenom s k : Quadratic)^3 := by
  rw [Matrix.det_fin_three]
  cases s <;> fin_cases k <;> decide

private def generator (s : Solid) (k : Fin 3) : VertexRotation s := by
  let B := generatorMatrix s k
  let d := generatorDenom s k
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (generatorDenom_ne_zero s k)
  let σ := Equiv.ofBijective (generatorLabels s k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨generatorLabels_injective s k, rfl⟩)
  refine ⟨(d : ℝ)⁻¹ • B.map toReal, σ, ?_, ?_, ?_⟩
  · have hB : (B.map toReal).transpose * B.map toReal =
        ((d : ℝ)^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      change (B.transpose.map toReal * B.map toReal) i j = _
      rw [← RingHom.map_matrix_mul, generator_orthogonal s k]
      by_cases e : i = j <;> simp [smul_eq_mul, d, e]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hB, smul_smul, smul_smul]
    have h : (d : ℝ)⁻¹ * (d : ℝ)⁻¹ * (d : ℝ)^2 = 1 := by field_simp
    rw [h, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin]
    change (d : ℝ)⁻¹ ^ 3 * (toReal.mapMatrix B).det = 1
    rw [← RingHom.map_det, generator_det s k, map_pow, map_natCast]
    change (d : ℝ)⁻¹ ^ 3 * (d : ℝ) ^ 3 = 1
    exact inv_pow (d : ℝ) 3 ▸ inv_mul_cancel₀ (pow_ne_zero _ hd)
  · intro a
    simp only [vertex_val, Matrix.mulVec_smul]
    congr 1
    funext j
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← toReal_raw,
      ← RingHom.map_mulVec, generator_acts s k, map_mul, map_natCast]
    change (d : ℝ)⁻¹ * ((d : ℝ) * toReal (exactRaw s (generatorLabels s k a) j)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    exact congrFun (toReal_raw s (generatorLabels s k a)) j

private theorem generator_apply (s : Solid) (k : Fin 3) (a : Fin s.count) :
    (generator s k).perm a = generatorLabels s k a := rfl

private def base (s : Solid) : Fin s.count := ⟨0, by cases s <;> decide⟩

/-- Words in the generators reached by following their label actions from vertex zero. -/
private def paths : (s : Solid) → Fin s.count → List (Fin 3)
  | tetra => ![[],[1,0],[1,0,0],[1]]
  | octa => ![[],[1],[0],[0,1],[0,0],[0,1,0]]
  | cube => ![[],[1,0],[1,0,0],[1],[1,0,0,2],[2],[1,2],[1,0,2]]
  | icosa => ![[],[1],[0,1,0,0],[0,0,1,0],[0],[1,0],[0,1],[1,0,1],
      [0,0],[1,0,0],[0,1,0],[0,0,1]]
  | dodeca => ![[],[1,0],[1,0,0],[1],[1,2,1],[1,2,0],[1,2,0,0],[1,2],[2],[2,1],
      [1,0,0,2,0],[1,2,1,2],[2,0],[2,1,0],[2,0,1],[1,0,2],[2,0,0],
      [2,1,0,0],[1,0,0,2],[1,0,2,0]]

private theorem paths_reach (s : Solid) :
    ∀ i, (paths s i).foldl (fun j k => generatorLabels s k j) (base s) = i := by
  cases s <;> decide

private def rotationWord (s : Solid) : List (Fin 3) → VertexRotation s
  | [] => VertexRotation.refl s
  | k :: ks => (generator s k).trans (rotationWord s ks)

private theorem rotationWord_apply (s : Solid) (w : List (Fin 3)) (a : Fin s.count) :
    (rotationWord s w).perm a = w.foldl (fun j k => generatorLabels s k j) a := by
  induction w generalizing a with
  | nil => rfl
  | cons k ks ih =>
    change (rotationWord s ks).perm ((generator s k).perm a) = _
    rw [generator_apply, ih]
    rfl

/-- Proposition 28. A proper rotation takes i to j while permuting the vertices. -/
theorem transitive (s : Solid) (i j : Fin s.count) :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin s.count)),
      M.transpose * M = 1 ∧ M.det = 1 ∧ σ i = j ∧
        ∀ a, M.mulVec (vertex s a).val = (vertex s (σ a)).val := by
  let A := rotationWord s (paths s i)
  let B := rotationWord s (paths s j)
  let C := A.symm.trans B
  have hi : A.perm (base s) = i := (rotationWord_apply s _ _).trans (paths_reach s i)
  have hj : B.perm (base s) = j := (rotationWord_apply s _ _).trans (paths_reach s j)
  refine ⟨C.matrix, C.perm, C.orthogonal, C.proper, ?_, C.acts⟩
  change B.perm (A.perm.symm i) = j
  rw [← hi, A.perm.symm_apply_apply, hj]

/-- Proposition 28. Consequence of transitivity in the form used in Theorem 26. -/
theorem homogeneous (s : Solid) : Homogeneous (vertex s) := by
  intro i j
  obtain ⟨M, σ, hM, _, hσ, hA⟩ := transitive s i j
  refine ⟨σ, hσ, fun a b => ?_⟩
  simp only [height, ← hA]
  exact dot_mulVec_of_transpose_mul_self M hM _ _

-- The level labels record the pole, antipode, zero, and the positive and negative
-- levels of each of the two remaining magnitudes. The table row is read in raw label order.
private def levelLabels : (s : Solid) → Fin s.count → Fin 7
  | tetra => ![0,4,4,4]
  | octa => ![0,1,2,2,2,2]
  | cube => ![0,4,4,4,1,3,3,3]
  | icosa => ![0,4,3,1,3,4,3,4,3,3,4,4]
  | dodeca => ![0,6,6,6,1,5,5,5,3,5,6,4,3,5,6,4,3,5,6,4]

private def nearDot : Solid → Quadratic
  | tetra | cube => 4
  | octa => 0
  | icosa => ⟨2, 2⟩
  | dodeca => ⟨0, 4⟩

private def nearHeight : Solid → ℝ
  | tetra | cube => 1/3
  | octa => 0
  | icosa => 1/τ
  | dodeca => τ/3

private def exactLevel (s : Solid) (k : Fin 7) : Quadratic :=
  ![exactNormSq s, -exactNormSq s, 0, nearDot s, -nearDot s, 4, -4] k

private def level (s : Solid) (k : Fin 7) : ℝ :=
  ![1, -1, 0, nearHeight s, -nearHeight s, 4 / rawNormSq s, -(4 / rawNormSq s)] k

private theorem exact_base_row (s : Solid) :
    ∀ i, exactDot (exactRaw s i) (exactRaw s (base s)) = exactLevel s (levelLabels s i) := by
  cases s <;> decide

private theorem nearDot_toReal (s : Solid) : toReal (nearDot s) / rawNormSq s = nearHeight s := by
  have hs : τ ≠ 0 := by positivity
  have hd : 10 + 2 * τ ≠ 0 := by positivity
  cases s <;> norm_num [nearDot, nearHeight, rawNormSq, toReal_pair, map_ofNat]
  · field_simp
    nlinarith [sqrt_five_sq]
  · ring

private theorem level_toReal (s : Solid) (k : Fin 7) :
    toReal (exactLevel s k) / rawNormSq s = level s k := by
  have hn := (rawNormSq_pos s).ne'
  fin_cases k <;> simp [exactLevel, level, toReal_norm, hn, nearDot_toReal, map_ofNat, neg_div]

private theorem height_base (s : Solid) (i : Fin s.count) :
    height (vertex s i) (vertex s (base s)) = level s (levelLabels s i) := by
  rw [height_eq_raw_dot, ← toReal_raw, ← toReal_raw, ← toReal_dot, exact_base_row, level_toReal]

private theorem height_sum_base (s : Solid) (f : ℝ → ℝ) :
    (∑ i, f (height (vertex s i) (vertex s (base s)))) = s.row f := by
  simp only [height_base]
  cases s
  all_goals
    first
    | change (∑ i : Fin 4, f (level tetra (levelLabels tetra i))) = _
    | change (∑ i : Fin 6, f (level octa (levelLabels octa i))) = _
    | change (∑ i : Fin 8, f (level cube (levelLabels cube i))) = _
    | change (∑ i : Fin 12, f (level icosa (levelLabels icosa i))) = _
    | change (∑ i : Fin 20, f (level dodeca (levelLabels dodeca i))) = _
    simp [Fin.sum_univ_succ, levelLabels, level, row, nearHeight, rawNormSq]
    ring_nf

/-- Proposition 28. Every vertex gives the stated level multiplicities. -/
theorem height_sum (s : Solid) (i : Fin s.count) (f : ℝ → ℝ) :
    (∑ j, f (height (vertex s j) (vertex s i))) = s.row f := by
  obtain ⟨σ, hσ, h⟩ := homogeneous s (base s) i
  calc
    _ = ∑ j, f (height (vertex s (σ j)) (vertex s i)) :=
      (Equiv.sum_comp σ (fun j => f (height (vertex s j) (vertex s i)))).symm
    _ = _ := by simp only [← hσ, h, height_sum_base]

private theorem base_ne_of_val_ne (s : Solid) (j : Fin s.count) (hj : j.val ≠ 0) :
    base s ≠ j := fun h => hj (congrArg Fin.val h).symm

private theorem base_max_height (s : Solid) :
    (∃ j, base s ≠ j ∧ height (vertex s j) (vertex s (base s)) = 1 - 2 * s.refusal) ∧
      ∀ j, base s ≠ j → height (vertex s j) (vertex s (base s)) ≤ 1 - 2 * s.refusal := by
  have hs := sqrt_five_bounds
  have hi : 1 / τ = τ / 5 := by
    have hn : τ ≠ 0 := by positivity
    field_simp
    nlinarith [sqrt_five_sq]
  simp only [height_base]
  have h : ∀ j, base s ≠ j → level s (levelLabels s j) ≤ 1 - 2 * s.refusal := by
    intro j hj
    cases s <;> simp only [count] at j <;> fin_cases j <;>
      first
      | exact (hj rfl).elim
      | dsimp [levelLabels, level, nearHeight, rawNormSq, refusal]
        linarith [hs.1, hs.2, hi]
  refine ⟨?_, h⟩
  cases s
  · refine ⟨(1 : Fin 4), base_ne_of_val_ne _ _ (by decide), ?_⟩
    norm_num [level, levelLabels, nearHeight, refusal]
  · refine ⟨(2 : Fin 6), base_ne_of_val_ne _ _ (by decide), ?_⟩
    norm_num [level, levelLabels, refusal]
  · refine ⟨(5 : Fin 8), base_ne_of_val_ne _ _ (by decide), ?_⟩
    norm_num [level, levelLabels, nearHeight, refusal]
  · refine ⟨(2 : Fin 12), base_ne_of_val_ne _ _ (by decide), ?_⟩
    rw [show level icosa (levelLabels icosa (2 : Fin 12)) = 1 / τ by rfl, hi]
    unfold refusal
    ring
  · refine ⟨(8 : Fin 20), base_ne_of_val_ne _ _ (by decide), ?_⟩
    simp [level, levelLabels, nearHeight, refusal]
    ring

private theorem max_height (s : Solid) (i : Fin s.count) :
    (∃ j, i ≠ j ∧ height (vertex s i) (vertex s j) = 1 - 2 * s.refusal) ∧
      ∀ j, i ≠ j → height (vertex s i) (vertex s j) ≤ 1 - 2 * s.refusal := by
  obtain ⟨σ, hσ, h⟩ := homogeneous s (base s) i
  obtain ⟨⟨k, hk, hlevel⟩, hbound⟩ := base_max_height s
  constructor
  · refine ⟨σ k, fun hne => hk (σ.injective (hσ.trans hne)), ?_⟩
    rw [height_comm, ← hσ, h, hlevel]
  · intro j hj
    have hne : base s ≠ σ.symm j := by
      intro he
      exact hj (hσ.symm.trans ((congrArg σ he).trans (σ.apply_symm_apply j)))
    have hj' := h (σ.symm j) (base s)
    rw [σ.apply_symm_apply, hσ] at hj'
    rw [height_comm, hj']
    exact hbound _ hne

private theorem neighbour_height_lt_one (s : Solid) : 1 - 2 * s.refusal < 1 := by
  cases s <;> unfold refusal <;> linarith [sqrt_five_bounds.2]

/-- Proposition 28. All the labels give distinct points. -/
theorem vertex_injective (s : Solid) : Function.Injective (vertex s) := by
  intro i j he
  by_contra hne
  have h := (max_height s i).2 j hne
  rw [← he, height_self] at h
  exact (not_le_of_gt (neighbour_height_lt_one s)) h

/-- Constructions 8 and 9. Every vertex has an edge and all edges have this length. -/
def EdgeLength (s : Solid) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i, ∃ j, s.Edge i j) ∧
    ∀ i j, s.Edge i j → chord (vertex s i).val (vertex s j).val = r

private theorem chord_le_iff_height_ge (x y z : Point) :
    chord x.val y.val ≤ chord x.val z.val ↔ height x z ≤ height x y := by
  have hy := chord_eq_no x y
  have hz := chord_eq_no x z
  have hsq : chord x.val y.val ^ 2 ≤ chord x.val z.val ^ 2 ↔
      chord x.val y.val ≤ chord x.val z.val :=
    sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← hsq]
  unfold yes at hy hz
  constructor <;> intro h <;> linarith

/-- Proposition 28 and Theorem 11. The classical edge lengths, with heights and probabilities. -/
theorem edge_reading (s : Solid) :
    (∀ i, ∃ j, s.Edge i j) ∧
    ∀ i j, (s.Edge i j ↔ height (vertex s i) (vertex s j) = 1 - 2 * s.refusal) ∧
      (s.Edge i j → 1 - yes (vertex s i) (vertex s j) = s.refusal ∧
        (chord (vertex s i).val (vertex s j).val / 2) ^ 2 = s.refusal) := by
  have hchar (i j : Fin s.count) :
      s.Edge i j ↔ height (vertex s i) (vertex s j) = 1 - 2 * s.refusal := by
    obtain ⟨⟨k, hk, hlevel⟩, hbound⟩ := max_height s i
    constructor
    · intro h
      have hle := (chord_le_iff_height_ge _ _ _).mp (h.2 k hk)
      rw [hlevel] at hle
      exact le_antisymm (hbound j h.1) hle
    · intro hj
      have hne : i ≠ j := by
        rintro rfl
        exact (ne_of_gt (neighbour_height_lt_one s)) ((height_self _).symm.trans hj)
      refine ⟨hne, fun a ha => (chord_le_iff_height_ge _ _ _).mpr ?_⟩
      rw [hj]
      exact hbound a ha
  constructor
  · intro i
    obtain ⟨j, _, hj⟩ := (max_height s i).1
    exact ⟨j, (hchar i j).mpr hj⟩
  · intro i j
    refine ⟨hchar i j, fun h => ?_⟩
    have hj := (hchar i j).mp h
    have he : 1 - yes (vertex s i) (vertex s j) = s.refusal := by
      unfold yes
      rw [hj]
      ring
    refine ⟨he, ?_⟩
    calc
      _ = chord (vertex s i).val (vertex s j).val ^ 2 / 4 := by ring
      _ = _ := (chord_eq_no _ _).trans he

/-- Proposition 28. A supporting plane with exactly the five vertices of a regular
pentagon. Consecutive labels on the face are nearest neighbours in the solid. -/
def Pentagon (p : Fin 5 → Fin dodeca.count) : Prop :=
  Function.Injective p ∧
    (∃ (n : Vec) (c : ℝ), n ≠ 0 ∧
      (∀ i, dot (vertex dodeca i).val n ≤ c) ∧
      ∀ i, dot (vertex dodeca i).val n = c ↔ i ∈ Set.range p) ∧
    ∀ a b, Edge dodeca (p a) (p b) ↔ a + 1 = b ∨ b + 1 = a

end FairCoin.Solid
