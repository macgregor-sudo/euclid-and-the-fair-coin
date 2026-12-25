module

public import FairCoin.Vertices

/-!
# The dodecahedron's incident faces

Exact quadratic coordinates certify the supporting planes and the edge cycles at
one vertex. Rotations carry these cycles and planes to every other vertex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace FairCoin.Solid

private abbrev DodecaLabel := Fin dodeca.count

local instance (n : ℕ) : OfNat (Fin dodeca.count) n := inferInstanceAs (OfNat (Fin 20) n)
local instance (n : ℕ) : OfNat (Fin icosa.count) n := inferInstanceAs (OfNat (Fin 12) n)

/-- The real embedding distinguishes numbers a + b√5 with integer coefficients. -/
private theorem exactToReal_injective : Function.Injective toReal := by
  unfold toReal
  apply Zsqrtd.lift_injective
  intro n hn
  exact Nat.prime_five.not_isSquare ⟨n.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hn⟩

/-- Evaluation in real coordinates preserves a raw scalar product. -/
private theorem exactDot_real (s t : Solid) (i : Fin s.count) (j : Fin t.count) :
    toReal (exactDot (exactRaw s i) (exactRaw t j)) =
      dot (raw (Real.sqrt 5) s i) (raw (Real.sqrt 5) t j) := by
  rw [toReal_dot, toReal_raw, toReal_raw]

/-- Dodecahedral heights are raw scalar products divided by the common squared norm. -/
private theorem height_eq_exact_iff (i j : DodecaLabel) (r : Quadratic) :
    height (vertex dodeca i) (vertex dodeca j) = toReal r / 12 ↔
      exactDot (exactRaw dodeca i) (exactRaw dodeca j) = r := by
  rw [height_eq_raw_dot, ← exactDot_real]
  change toReal (exactDot (exactRaw dodeca i) (exactRaw dodeca j)) / 12 = toReal r / 12 ↔ _
  constructor
  · intro h
    exact exactToReal_injective (by linarith)
  · intro h
    rw [h]

/-- Adjacent dodecahedral vertices have raw scalar product four times the positive root of five. -/
private abbrev ExactAdjacent (i j : DodecaLabel) : Prop :=
  exactDot (exactRaw dodeca i) (exactRaw dodeca j) = ⟨0, 4⟩

private theorem edge_exact (i j : DodecaLabel) : dodeca.Edge i j ↔ ExactAdjacent i j := by
  rw [((edge_reading dodeca).2 i j).1]
  have heq : 1 - 2 * dodeca.refusal = toReal ⟨0, 4⟩ / 12 := by
    rw [toReal_pair]
    simp only [refusal, Int.cast_ofNat, Int.cast_zero, zero_add]
    ring
  rw [heq, height_eq_exact_iff]

private theorem exactAdjacent_comm (i j : DodecaLabel) : ExactAdjacent i j ↔ ExactAdjacent j i := by
  simp only [ExactAdjacent, exactDot, mul_comm]

private theorem height_one_third (i j : DodecaLabel) :
    height (vertex dodeca i) (vertex dodeca j) = 1 / 3 ↔
      exactDot (exactRaw dodeca i) (exactRaw dodeca j) = ⟨4, 0⟩ := by
  have h : toReal ⟨4, 0⟩ / 12 = (1 : ℝ) / 3 := by norm_num [toReal_pair]
  rw [← h, height_eq_exact_iff]

/-- Neighbours in the order of the dodecahedral coordinate labels. -/
private def neighbors : DodecaLabel → Fin 3 → DodecaLabel :=
  ![![8, 12, 16], ![11, 13, 18], ![10, 15, 17], ![9, 14, 19],
    ![11, 15, 19], ![8, 14, 17], ![9, 12, 18], ![10, 13, 16],
    ![0, 5, 9], ![3, 6, 8], ![2, 7, 11], ![1, 4, 10],
    ![0, 6, 13], ![1, 7, 12], ![3, 5, 15], ![2, 4, 14],
    ![0, 7, 17], ![2, 5, 16], ![1, 6, 19], ![3, 4, 18]]

/-- The neighbour table is computed from the raw scalar products. -/
private theorem neighbors_exact :
    ∀ i j : DodecaLabel, ExactAdjacent i j ↔ ∃ a : Fin 3, neighbors i a = j := by
  decide

/-- Two distinct neighbours at label zero have raw scalar product four. -/
private theorem base_neighbor_dot : ∀ a b : Fin 3, a ≠ b →
    exactDot (exactRaw dodeca (neighbors 0 a)) (exactRaw dodeca (neighbors 0 b)) = ⟨4, 0⟩ := by
  decide

/-- A rotation of the vertices preserves every height. -/
private theorem height_rotate (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose * M = 1)
    (σ : Equiv.Perm DodecaLabel)
    (hσ : ∀ a, M.mulVec (vertex dodeca a).val = (vertex dodeca (σ a)).val)
    (a b : DodecaLabel) :
    height (vertex dodeca (σ a)) (vertex dodeca (σ b)) =
      height (vertex dodeca a) (vertex dodeca b) := by
  unfold height
  rw [← hσ a, ← hσ b, dot_mulVec_of_transpose_mul_self M hM]

/-- The edge test is preserved by a rotation of the vertex labels. -/
private theorem edge_rotate (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose * M = 1)
    (σ : Equiv.Perm DodecaLabel)
    (hσ : ∀ a, M.mulVec (vertex dodeca a).val = (vertex dodeca (σ a)).val)
    (a b : DodecaLabel) : dodeca.Edge (σ a) (σ b) ↔ dodeca.Edge a b := by
  rw [((edge_reading dodeca).2 (σ a) (σ b)).1, ((edge_reading dodeca).2 a b).1,
    height_rotate M hM σ hσ]

/-- Proposition 28. All face diagonals have cube-edge length. -/
theorem diagonal_length (p : Fin 5 → Fin dodeca.count) (hp : Pentagon p) (a : Fin 5) :
    EdgeLength cube (chord (vertex dodeca (p a)).val (vertex dodeca (p (a+2))).val) ∧
      height (vertex dodeca (p a)) (vertex dodeca (p (a+2))) = 1/3 := by
  let i := p a
  let j := p (a + 2)
  let b := p (a + 1)
  have hib : dodeca.Edge i b := (hp.2.2 _ _).2 (Or.inl rfl)
  have hjb : dodeca.Edge j b := (hp.2.2 _ _).2 (Or.inr (by rw [add_assoc]; rfl))
  have hij : i ≠ j := fun h => (by decide : ∀ a : Fin 5, a ≠ a + 2) a (hp.1 h)
  obtain ⟨M, σ, hM, _, hzero, hσ⟩ := transitive dodeca b (0 : DodecaLabel)
  have hie : ExactAdjacent (σ i) 0 := by
    rw [← hzero, ← edge_exact, edge_rotate M hM σ hσ]
    exact hib
  have hje : ExactAdjacent (σ j) 0 := by
    rw [← hzero, ← edge_exact, edge_rotate M hM σ hσ]
    exact hjb
  obtain ⟨u, hu⟩ := (neighbors_exact 0 (σ i)).mp ((exactAdjacent_comm _ _).mp hie)
  obtain ⟨v, hv⟩ := (neighbors_exact 0 (σ j)).mp ((exactAdjacent_comm _ _).mp hje)
  have huv : u ≠ v := by
    intro he
    subst v
    exact hij (σ.injective (hu.symm.trans hv))
  have hheight : height (vertex dodeca i) (vertex dodeca j) = 1 / 3 := by
    rw [← height_rotate M hM σ hσ, height_one_third, ← hu, ← hv]
    exact base_neighbor_dot u v huv
  let c := chord (vertex dodeca i).val (vertex dodeca j).val
  have hc : c ^ 2 / 4 = 1 / 3 := by
    change chord (vertex dodeca i).val (vertex dodeca j).val ^ 2 / 4 = _
    rw [chord_eq_no, yes, hheight]
    norm_num
  have hcn : 0 ≤ c := chord_nonneg _ _
  change EdgeLength cube c ∧ _
  refine ⟨⟨lt_of_le_of_ne hcn (by intro hz; rw [← hz] at hc; norm_num at hc),
    (edge_reading cube).1, ?_⟩, hheight⟩
  intro k l hkl
  have hlen := (((edge_reading cube).2 k l).2 hkl).2
  change (chord (vertex cube k).val (vertex cube l).val / 2) ^ 2 = 1 / 3 at hlen
  apply (sq_eq_sq₀ (chord_nonneg _ _) hcn).mp
  rw [div_pow] at hlen
  norm_num at hlen
  linarith

/-- The three cycles through label zero, in cyclic order on each face. -/
private def baseFace : Fin 3 → Fin 5 → DodecaLabel :=
  ![![0, 8, 5, 17, 16], ![0, 12, 6, 9, 8], ![0, 16, 7, 13, 12]]

/-- Raw icosahedral labels supply outward normals to the three faces at the
vertex labelled zero. -/
private def faceNormal : Fin 3 → Fin icosa.count := ![0, 4, 8]

/-- The supporting normal reaches exactly four distinct scalar product levels. -/
private theorem face_support_values : ∀ k : Fin 3, ∀ i : DodecaLabel,
    let d := exactDot (exactRaw dodeca i) (exactRaw icosa (faceNormal k))
    d = ⟨6, 2⟩ ∨ d = ⟨-6, -2⟩ ∨ d = ⟨-2, 2⟩ ∨ d = ⟨2, -2⟩ := by
  decide

/-- Exactly the five listed vertices achieve the maximum raw projection. -/
private theorem face_support_members : ∀ k : Fin 3, ∀ i : DodecaLabel,
    exactDot (exactRaw dodeca i) (exactRaw icosa (faceNormal k)) = ⟨6, 2⟩ ↔
      ∃ a : Fin 5, baseFace k a = i := by
  decide

private theorem baseFace_injective : ∀ k : Fin 3, ∀ a b : Fin 5,
    baseFace k a = baseFace k b → a = b := by
  decide

private theorem baseFace_edges : ∀ k : Fin 3, ∀ a b : Fin 5,
    ExactAdjacent (baseFace k a) (baseFace k b) ↔ a + 1 = b ∨ b + 1 = a := by
  decide

/-- Each listed cycle is cut out by a supporting plane. -/
private theorem baseFace_pentagon (k : Fin 3) : Pentagon (baseFace k) := by
  let n := raw (Real.sqrt 5) icosa (faceNormal k)
  let t : ℝ := (Real.sqrt 12)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : n ≠ 0 := by
    intro he
    have hp := raw_pos icosa (faceNormal k)
    change 0 < dot n n at hp
    simp [he, dot] at hp
  have hraw (i : DodecaLabel) : dot (vertex dodeca i).val n =
      t * toReal (exactDot (exactRaw dodeca i) (exactRaw icosa (faceNormal k))) := by
    rw [vertex_val, dot_smul_left, exactDot_real]
    rfl
  refine ⟨baseFace_injective k, ⟨n, t * toReal ⟨6, 2⟩, hn, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hraw]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rcases face_support_values k i with h | h | h | h <;>
      rw [h] <;> norm_num [toReal_pair] <;> linarith [sqrt_five_bounds.1]
  · intro i
    rw [hraw, mul_right_inj' ht.ne', exactToReal_injective.eq_iff]
    exact face_support_members k i
  · intro a b
    rw [edge_exact]
    exact baseFace_edges k a b

/-- Starting and ending neighbours, followed by one more step inward from each. -/
private def baseWalk (a d b c : Fin 3) : Fin 5 → DodecaLabel :=
  ![0, neighbors 0 a, neighbors (neighbors 0 a) b, neighbors (neighbors 0 d) c, neighbors 0 d]

/-- The two inward steps can close a simple cycle only in one of the two orientations
of one of the three listed faces. -/
private theorem baseWalk_faces : ∀ a d b c : Fin 3,
    ExactAdjacent (neighbors (neighbors 0 a) b) (neighbors (neighbors 0 d) c) →
    ∃ k : Fin 3,
      (∀ j, baseWalk a d b c j = baseFace k j) ∨
      (∀ j, baseWalk a d b c j = baseFace k (-j)) := by
  decide

/-- A closed walk of length five through label zero has the range of a listed face. -/
private theorem baseFace_exhaustive (q : Fin 5 → DodecaLabel)
    (hedge : ∀ a : Fin 5, dodeca.Edge (q a) (q (a + 1))) (hzero : 0 ∈ Set.range q) :
    ∃ k, Set.range q = Set.range (baseFace k) := by
  obtain ⟨a₀, ha₀⟩ := hzero
  let r := fun j : Fin 5 => q (a₀ + j)
  have hr0 : r 0 = 0 := by simpa [r] using ha₀
  have hre (j : Fin 5) : ExactAdjacent (r j) (r (j + 1)) := by
    apply (edge_exact _ _).mp
    simpa only [r, add_assoc] using hedge (a₀ + j)
  have he1 : ExactAdjacent 0 (r 1) := by simpa only [zero_add, hr0] using hre 0
  have he4 : ExactAdjacent (r 4) 0 := by
    simpa only [show (4 : Fin 5) + 1 = 0 by decide, hr0] using hre 4
  obtain ⟨a, ha⟩ := (neighbors_exact _ _).mp he1
  obtain ⟨d, hd⟩ := (neighbors_exact _ _).mp ((exactAdjacent_comm _ _).mp he4)
  have he2 : ExactAdjacent (neighbors 0 a) (r 2) := by
    rw [ha]
    exact hre 1
  have he3 : ExactAdjacent (neighbors 0 d) (r 3) := by
    rw [hd]
    exact (exactAdjacent_comm _ _).mp (hre 3)
  obtain ⟨b, hb⟩ := (neighbors_exact _ _).mp he2
  obtain ⟨c, hc⟩ := (neighbors_exact _ _).mp he3
  have hclose : ExactAdjacent (neighbors (neighbors 0 a) b) (neighbors (neighbors 0 d) c) := by
    rw [hb, hc]
    exact hre 2
  have hwalk : baseWalk a d b c = r := by
    funext j
    fin_cases j
    · exact hr0.symm
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hrange : Set.range r = Set.range q := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨a₀ + j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j - a₀, by simp [r, add_comm a₀]⟩
  obtain ⟨k, hk | hk⟩ := baseWalk_faces a d b c hclose
  · exact ⟨k, hrange.symm.trans (congrArg Set.range (hwalk.symm.trans (funext hk)))⟩
  · refine ⟨k, ?_⟩
    have hr : r = baseFace k ∘ Neg.neg := hwalk.symm.trans (funext hk)
    rw [← hrange, hr]
    ext x
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨-j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨-j, by simpa [Function.comp_apply] using hj⟩

/-- A bijection of labels transports membership in a face range. -/
private theorem image_mem_range_iff {α β γ : Type} (e : β ≃ γ) (f : α → β) (a : β) :
    e a ∈ Set.range (e ∘ f) ↔ a ∈ Set.range f :=
  ⟨fun ⟨i, hi⟩ => ⟨i, e.injective hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg e hi⟩⟩

/-- Rotating a supporting normal and its five vertices preserves the face. -/
private theorem pentagon_rotate (p : Fin 5 → DodecaLabel) (hp : Pentagon p)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose * M = 1) (σ : Equiv.Perm DodecaLabel)
    (hσ : ∀ a, M.mulVec (vertex dodeca a).val = (vertex dodeca (σ a)).val) :
    Pentagon (σ ∘ p) := by
  obtain ⟨hinj, ⟨n, c, hn, hupper, hface⟩, hedge⟩ := hp
  have hn' : M.mulVec n ≠ 0 := by
    intro he
    have hd := dot_mulVec_of_transpose_mul_self M hM n n
    rw [he] at hd
    have hdot : dot n n = 0 := by simpa [dot] using hd.symm
    apply hn
    exact (dotProduct_self_eq_zero (v := n)).mp (by simpa [dotProduct, Fin.sum_univ_three, dot] using hdot)
  have hproj (i : DodecaLabel) :
      dot (vertex dodeca (σ i)).val (M.mulVec n) = dot (vertex dodeca i).val n := by
    rw [← hσ i, dot_mulVec_of_transpose_mul_self M hM]
  refine ⟨σ.injective.comp hinj, ⟨M.mulVec n, c, hn', ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [hproj]
    exact hupper j
  · intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [hproj, image_mem_range_iff]
    exact hface j
  · intro a b
    rw [Function.comp_apply, Function.comp_apply, edge_rotate M hM σ hσ]
    exact hedge a b

/-- The second label of a diagonal is chosen by the direction around the face. -/
private def baseEnds (a : Fin 3 × Bool) : DodecaLabel :=
  baseFace a.1 (if a.2 then 2 else 3)

private theorem baseEnds_injective : ∀ a b, baseEnds a = baseEnds b → a = b := by
  decide

private theorem baseEnds_exact : ∀ i : DodecaLabel,
    (∃ a, baseEnds a = i) ↔ exactDot (exactRaw dodeca i) (exactRaw dodeca 0) = ⟨4, 0⟩ := by
  decide

/-- Among the three faces at the vertex labelled zero, the first diagonal of each
belongs to that face alone. -/
private theorem baseFace_key : ∀ a b : Fin 3,
    (∃ j : Fin 5, baseFace b j = baseFace a 2) → a = b := by
  decide

/-- Proposition 28. Three faces incident at each B, each with two diagonals.
The six ends are distinct and comprise the entire height-1/3 level. -/
theorem diagonals (i : Fin dodeca.count) :
    ∃ p : Fin 3 → Fin 5 → Fin dodeca.count,
      (∀ k, Pentagon (p k) ∧ p k 0 = i) ∧
      (∀ a b, Set.range (p a) = Set.range (p b) → a = b) ∧
      (∀ q, Pentagon q → i ∈ Set.range q → ∃ k, Set.range q = Set.range (p k)) ∧
      (let ends := fun a : Fin 3 × Bool => p a.1 (if a.2 then 2 else 3)
       Function.Injective ends ∧
         ∀ j, j ∈ Set.range ends ↔ height (vertex dodeca j) (vertex dodeca i) = 1/3) := by
  obtain ⟨M, σ, hM, _, hσ0, hσ⟩ := transitive dodeca (0 : DodecaLabel) i
  refine ⟨fun k => σ ∘ baseFace k, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨pentagon_rotate _ (baseFace_pentagon k) M hM σ hσ, ?_⟩
    have h0 : baseFace k 0 = 0 := (by decide : ∀ k : Fin 3, baseFace k 0 = 0) k
    change σ (baseFace k 0) = i
    rw [h0, hσ0]
  · intro a b he
    apply baseFace_key a b
    apply (image_mem_range_iff σ (baseFace b) (baseFace a 2)).mp
    rw [← he]
    exact ⟨2, rfl⟩
  · intro q hq hi
    have hzero : 0 ∈ Set.range (σ.symm ∘ q) := by
      obtain ⟨a, ha⟩ := hi
      exact ⟨a, by simp [Function.comp_apply, ha, ← hσ0]⟩
    have hqedge (a : Fin 5) : dodeca.Edge ((σ.symm ∘ q) a) ((σ.symm ∘ q) (a + 1)) := by
      apply (edge_rotate M hM σ hσ _ _).mp
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (hq.2.2 a (a + 1)).mpr (Or.inl rfl)
    obtain ⟨k, hk⟩ := baseFace_exhaustive _ hqedge hzero
    have heq : σ ∘ (σ.symm ∘ q) = q := by
      funext a
      simp
    refine ⟨k, ?_⟩
    change Set.range q = Set.range (σ ∘ baseFace k)
    calc
      Set.range q = Set.range (σ ∘ (σ.symm ∘ q)) := congrArg Set.range heq.symm
      _ = σ '' Set.range (σ.symm ∘ q) := Set.range_comp _ _
      _ = σ '' Set.range (baseFace k) := by rw [hk]
      _ = Set.range (σ ∘ baseFace k) := (Set.range_comp _ _).symm
  · change Function.Injective (σ ∘ baseEnds) ∧ _
    refine ⟨σ.injective.comp baseEnds_injective, ?_⟩
    intro j
    obtain ⟨a, rfl⟩ := σ.surjective j
    change σ a ∈ Set.range (σ ∘ baseEnds) ↔ _
    rw [image_mem_range_iff, ← hσ0, height_rotate M hM σ hσ, height_one_third]
    exact baseEnds_exact a

end FairCoin.Solid
