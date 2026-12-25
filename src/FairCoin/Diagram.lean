module

public import FairCoin.Faces

/-!
# Euclid’s five edges on a diameter
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin.Solid

namespace Diagram

/-- Construction 8. The opposite pole. C is the zero vector and B is b.val. -/
def A (b : Point) : Vec := -b.val
/-- Construction 8. The cut one third of the radius from C towards B. -/
def D (b : Point) : Vec := (1/3 : ℝ) • b.val
/-- Construction 8. The point on the arc above D. E is u.val. -/
def F (b u : Point) : Vec := D b + (Real.sqrt 8 / 3) • u.val
/-- Construction 9. The top of the perpendicular of length AB. -/
def G (b u : Point) : Vec := A b + (2 : ℝ) • u.val
/-- Construction 9. Intersection of CG and the semicircle. -/
def H (b u : Point) : Vec := (1 / Real.sqrt 5) • G b u
/-- Construction 9. The foot of H. -/
def K (b u : Point) : Vec := foot (H b u) b
/-- Construction 9. The reflection of K across C. -/
def L (b u : Point) : Vec := - K b u
/-- Construction 9. The point on the arc above L. -/
def M (b u : Point) : Vec := L b u + (2 / Real.sqrt 5) • u.val
/-- Construction 9. The greater part of the golden section as a fraction of the whole. -/
def golden : ℝ := (Real.sqrt 5 - 1) / 2
/-- Construction 9. The division point between B and F. -/
def N (b u : Point) : Vec := b.val + golden • (F b u - b.val)
/-- Construction 10. The foot of N. -/
def P (b u : Point) : Vec := foot (N b u) b

/-- Coordinates in the plane spanned by the two marked unit radii. -/
private def plane (b u : Point) (s t : ℝ) : Vec := s • b.val + t • u.val

/-- The signed projection onto the first radius is the first coordinate. -/
private theorem plane_height (b u : Point) (hu : height b u = 0) (s t : ℝ) :
    dot (plane b u s t) b.val = s := by
  have hbu : dot b.val u.val = 0 := hu
  rw [plane, dot_add_left, dot_smul_left, dot_smul_left, b.property,
    dot_comm u.val b.val, hbu, mul_one, mul_zero, add_zero]

/-- Orthogonality gives the squared length as the sum of the two coordinate squares. -/
private theorem plane_sq (b u : Point) (hu : height b u = 0) (s t : ℝ) :
    dot (plane b u s t) (plane b u s t) = s ^ 2 + t ^ 2 := by
  have hbu : dot b.val u.val = 0 := hu
  simp only [plane, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    b.property, u.property, dot_comm u.val b.val, hbu]
  ring

/-- The squared distance in the diagram uses the differences of the two coordinates. -/
private theorem plane_chord_sq (b u : Point) (hu : height b u = 0) (s t s' t' : ℝ) :
    chord (plane b u s t) (plane b u s' t') ^ 2 = (s - s') ^ 2 + (t - t') ^ 2 := by
  rw [chord_sq]
  have he : plane b u s t - plane b u s' t' = plane b u (s - s') (t - t') := by
    funext i
    simp only [plane, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [he, plane_sq b u hu]

private theorem b_plane (b u : Point) : b.val = plane b u 1 0 := by simp [plane]

private theorem u_plane (b u : Point) : u.val = plane b u 0 1 := by simp [plane]

private theorem A_plane (b u : Point) : A b = plane b u (-1) 0 := by simp [A, plane]

private theorem F_plane (b u : Point) : F b u = plane b u (1 / 3) (Real.sqrt 8 / 3) := rfl

private theorem G_plane (b u : Point) : G b u = plane b u (-1) 2 := by simp [G, A, plane]

private abbrev invRootFive : ℝ := 1 / Real.sqrt 5

private theorem root_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem root_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor <;> nlinarith [root_five_sq, Real.sqrt_nonneg (5 : ℝ)]

private theorem inv_root_five_eq : invRootFive = Real.sqrt 5 / 5 := by
  have hp : 0 < Real.sqrt 5 := Real.sqrt_pos_of_pos (by norm_num)
  change 1 / Real.sqrt 5 = Real.sqrt 5 / 5
  field_simp
  nlinarith [root_five_sq]

private theorem inv_root_five_sq : invRootFive ^ 2 = 1 / 5 := by
  change (1 / Real.sqrt 5) ^ 2 = 1 / 5
  rw [div_pow, one_pow, root_five_sq]

private theorem inv_root_five_mem : invRootFive ∈ Set.Ioo 0 1 := by
  rw [inv_root_five_eq]
  exact ⟨by linarith [root_five_bounds.1], by linarith [root_five_bounds.2]⟩

private theorem H_plane (b u : Point) :
    H b u = plane b u (-invRootFive) (2 * invRootFive) := by
  rw [H, G_plane b u]
  funext i
  simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem K_axis (b u : Point) (hu : height b u = 0) :
    K b u = (-invRootFive) • b.val := by
  rw [K, foot, H_plane, plane_height b u hu]

private theorem L_axis (b u : Point) (hu : height b u = 0) :
    L b u = invRootFive • b.val := by simp [L, K_axis b u hu]

private theorem M_plane (b u : Point) (hu : height b u = 0) :
    M b u = plane b u invRootFive (2 * invRootFive) := by
  rw [M, L_axis b u hu, plane]
  congr 2
  unfold invRootFive
  ring

private theorem golden_bounds : 1 / 2 < golden ∧ golden < 1 := by
  unfold golden
  constructor
  · linarith [root_five_bounds.1]
  · linarith [root_five_bounds.2]

/-- The greater part squared equals the smaller part, with the whole taken as one. -/
private theorem golden_sq : golden ^ 2 = 1 - golden := by
  unfold golden
  nlinarith [root_five_sq]

private theorem N_plane (b u : Point) :
    N b u = plane b u (1 - (2 / 3) * golden) (golden * (Real.sqrt 8 / 3)) := by
  rw [N, F_plane]
  funext i
  simp only [plane, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem P_axis (b u : Point) (hu : height b u = 0) :
    P b u = (1 - (2 / 3) * golden) • b.val := by
  rw [P, foot, N_plane, plane_height b u hu]

/-- Equal nonnegative squared lengths determine the same chord length. -/
private theorem chord_eq_of_sq (x y : Vec) (r : ℝ) (hr : 0 ≤ r)
    (h : chord x y ^ 2 = r ^ 2) : chord x y = r :=
  (sq_eq_sq₀ (chord_nonneg x y) hr).mp h

/-- The chance of no, a quarter of the squared length, fixes a nonnegative chord
length for every edge. -/
private theorem edgeLength_of_sq (s : Solid) (r : ℝ) (hr : 0 ≤ r)
    (hp : 0 < s.refusal) (hsq : r ^ 2 = 4 * s.refusal) : EdgeLength s r := by
  obtain ⟨hex, hread⟩ := edge_reading s
  refine ⟨lt_of_le_of_ne hr (Ne.symm (by intro he; rw [he] at hsq; nlinarith)),
    hex, fun i j hij => ?_⟩
  have h := ((hread i j).2 hij).2
  apply chord_eq_of_sq _ _ _ hr
  rw [hsq]
  nlinarith

/-- Two edge lengths on the same solid agree by evaluating both at one edge. -/
private theorem edgeLength_unique {s : Solid} (i : Fin s.count) {r t : ℝ}
    (hr : EdgeLength s r) (ht : EdgeLength s t) : r = t := by
  obtain ⟨j, hj⟩ := hr.2.1 i
  exact (hr.2.2 i j hj).symm.trans (ht.2.2 i j hj)

private theorem AB_length (b : Point) : chord (A b) b.val = 2 := diameter b

private theorem AD_length (b : Point) : chord (A b) (D b) = 4 / 3 := by
  rw [show A b = (-1 : ℝ) • b.val by simp [A], D, chord_axis]
  norm_num

private theorem DB_length (b : Point) : chord (D b) b.val = 2 / 3 := by
  unfold D
  have h := chord_axis b (1 / 3) 1
  rw [one_smul] at h
  rw [h]
  norm_num

private theorem CB_length (b : Point) : chord 0 b.val = 1 := by
  have h := chord_axis b 0 1
  rw [zero_smul, one_smul] at h
  simpa using h

/-- The squared distance from D to the arc above it. -/
private theorem rise_sq : (Real.sqrt 8 / 3) ^ 2 = 8 / 9 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem BF_sq (b u : Point) (hu : height b u = 0) :
    chord b.val (F b u) ^ 2 = 4 / 3 := by
  rw [b_plane b u, F_plane, plane_chord_sq b u hu, zero_sub, neg_sq, rise_sq]
  norm_num

private theorem BF_pos (b u : Point) (hu : height b u = 0) :
    0 < chord b.val (F b u) :=
  lt_of_le_of_ne (chord_nonneg _ _) (Ne.symm (by
    intro he
    have h := BF_sq b u hu
    rw [he] at h
    norm_num at h))

private theorem LB_length (b u : Point) (hu : height b u = 0) :
    chord (L b u) b.val = 1 - invRootFive := by
  rw [L_axis b u hu]
  have h := chord_axis b invRootFive 1
  rw [one_smul, abs_of_nonpos (sub_nonpos.mpr (inv_root_five_mem.2.le))] at h
  linarith

private theorem NB_length (b u : Point) (hu : height b u = 0) :
    chord (N b u) b.val = golden * chord b.val (F b u) := by
  apply chord_eq_of_sq _ _ _ (mul_nonneg (by linarith [golden_bounds.1]) (chord_nonneg _ _))
  have h := BF_sq b u hu
  rw [mul_pow, h, N_plane, b_plane b u, plane_chord_sq b u hu]
  calc
    _ = golden ^ 2 * ((2 / 3) ^ 2 + (Real.sqrt 8 / 3) ^ 2) := by ring
    _ = _ := by rw [rise_sq]; ring

private theorem NF_length (b u : Point) (hu : height b u = 0) :
    chord (N b u) (F b u) = (1 - golden) * chord b.val (F b u) := by
  apply chord_eq_of_sq _ _ _ (mul_nonneg (sub_nonneg.mpr golden_bounds.2.le) (chord_nonneg _ _))
  have h := BF_sq b u hu
  rw [mul_pow, h, N_plane, F_plane, plane_chord_sq b u hu]
  calc
    _ = (1 - golden) ^ 2 * ((2 / 3) ^ 2 + (Real.sqrt 8 / 3) ^ 2) := by ring
    _ = _ := by rw [rise_sq]; ring

private theorem DP_length (b u : Point) (hu : height b u = 0) :
    chord (D b) (P b u) = (2 / 3) * (1 - golden) := by
  rw [D, P_axis b u hu, chord_axis, abs_of_nonpos (by linarith [golden_bounds.2])]
  ring

/-- Construction 8. The diameter division, perpendiculars and three edge lengths. -/
theorem first_edges (b u : Point) (hu : height b u = 0) :
    A b + b.val = 0 ∧ chord (A b) b.val = 2 ∧
    chord (A b) (D b) = 2 * chord (D b) b.val ∧
    foot u.val b = 0 ∧ dot (F b u) (F b u) = 1 ∧ foot (F b u) b = D b ∧
    EdgeLength tetra (chord (A b) (F b u)) ∧ EdgeLength octa (chord b.val u.val) ∧
    EdgeLength cube (chord b.val (F b u)) := by
  refine ⟨neg_add_cancel _, AB_length b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AD_length, DB_length]
    norm_num
  · rw [foot, dot_comm, show dot b.val u.val = 0 from hu, zero_smul]
  · rw [F_plane, plane_sq b u hu]
    rw [rise_sq]
    norm_num
  · rw [foot, F_plane, plane_height b u hu, D]
  · apply edgeLength_of_sq _ _ (chord_nonneg _ _) (by norm_num [refusal])
    rw [A_plane b u, F_plane, plane_chord_sq b u hu]
    dsimp [refusal]
    rw [zero_sub, neg_sq, rise_sq]
    norm_num
  · apply edgeLength_of_sq _ _ (chord_nonneg _ _) (by norm_num [refusal])
    rw [b_plane b u, u_plane b u, plane_chord_sq b u hu]
    norm_num [refusal]
  · apply edgeLength_of_sq _ _ (chord_nonneg _ _) (by norm_num [refusal])
    rw [BF_sq b u hu]
    norm_num [refusal]

/-- Construction 9. The second perpendicular, the arc and the greater part of BF. -/
theorem last_edges (b u : Point) (hu : height b u = 0) :
    dot (G b u - A b) b.val = 0 ∧ chord (G b u) (A b) = chord (A b) b.val ∧
    dot (H b u) (H b u) = 1 ∧ (1 / Real.sqrt 5 : ℝ) ∈ Set.Ioo 0 1 ∧
    dot (K b u) b.val < 0 ∧ chord 0 (K b u) = chord 0 (L b u) ∧
    dot (M b u) (M b u) = 1 ∧ foot (M b u) b = L b u ∧
    EdgeLength icosa (chord (M b u) b.val) ∧
    1/2 < golden ∧ golden < 1 ∧
    0 < chord (N b u) (F b u) ∧ chord (N b u) (F b u) < chord (N b u) b.val ∧
    chord (F b u) b.val / chord (N b u) b.val =
      chord (N b u) b.val / chord (N b u) (F b u) ∧
    EdgeLength dodeca (chord (N b u) b.val) := by
  have hg := golden_bounds
  have hbf := BF_pos b u hu
  refine ⟨?_, ?_, ?_, inv_root_five_mem, ?_, ?_, ?_, ?_, ?_, hg.1, hg.2, ?_, ?_, ?_, ?_⟩
  · rw [dot_sub_left, G_plane, A_plane b u, plane_height b u hu, plane_height b u hu, sub_self]
  · rw [AB_length]
    apply chord_eq_of_sq _ _ _ (by norm_num)
    rw [G_plane, A_plane b u, plane_chord_sq b u hu]
    norm_num
  · rw [H_plane, plane_sq b u hu]
    nlinarith [inv_root_five_sq]
  · rw [K_axis b u hu, dot_smul_left, b.property, mul_one]
    exact neg_lt_zero.mpr inv_root_five_mem.1
  · rw [K_axis b u hu, L_axis b u hu]
    have hk := chord_axis b 0 (-invRootFive)
    have hl := chord_axis b 0 invRootFive
    rw [zero_smul] at hk hl
    rw [hk, hl, zero_sub, zero_sub, neg_neg, abs_neg]
  · rw [M_plane b u hu, plane_sq b u hu]
    nlinarith [inv_root_five_sq]
  · rw [foot, M_plane b u hu, plane_height b u hu, L_axis b u hu]
  · apply edgeLength_of_sq _ _ (chord_nonneg _ _) (by unfold refusal; linarith [root_five_bounds.2])
    rw [M_plane b u hu, b_plane b u, plane_chord_sq b u hu]
    change (invRootFive - 1) ^ 2 + (2 * invRootFive - 0) ^ 2 = 4 * ((5 - Real.sqrt 5) / 10)
    nlinarith [inv_root_five_sq, inv_root_five_eq]
  · rw [NF_length b u hu]
    exact mul_pos (sub_pos.mpr hg.2) hbf
  · rw [NF_length b u hu, NB_length b u hu]
    exact mul_lt_mul_of_pos_right (by linarith [hg.1]) hbf
  · rw [chord_comm (F b u) b.val, NB_length b u hu, NF_length b u hu]
    have hg0 : golden ≠ 0 := by linarith [hg.1]
    have hg1 : 1 - golden ≠ 0 := (sub_pos.mpr hg.2).ne'
    field_simp [hbf.ne', hg0, hg1]
    nlinarith [golden_sq]
  · apply edgeLength_of_sq _ _ (chord_nonneg _ _) (by unfold refusal; linarith [root_five_bounds.2])
    rw [NB_length b u hu, mul_pow, BF_sq b u hu, golden_sq]
    unfold golden refusal
    ring

/-- Construction 10. Projection of the interior point N and the three ratios. -/
theorem projection (b u : Point) (hu : height b u = 0) :
    dot (N b u) (N b u) < 1 ∧ dot (N b u - P b u) b.val = 0 ∧
    dot (D b) b.val < dot (P b u) b.val ∧ dot (P b u) b.val < 1 ∧
    chord (D b) (P b u) / chord (D b) b.val = chord (N b u) (F b u) / chord b.val (F b u) ∧
    chord (D b) (P b u) / chord (D b) b.val =
      chord (N b u) b.val ^ 2 / chord b.val (F b u) ^ 2 ∧
    chord (D b) (P b u) / chord (A b) b.val =
      chord (N b u) b.val ^ 2 / chord (A b) b.val ^ 2 := by
  have hbf := BF_pos b u hu
  have hdp := DP_length b u hu
  have hnb := NB_length b u hu
  have hd : dot (D b) b.val = 1 / 3 := by rw [D, dot_smul_left, b.property, mul_one]
  have hp : dot (P b u) b.val = 1 - (2 / 3) * golden := by
    rw [P_axis b u hu, dot_smul_left, b.property, mul_one]
  refine ⟨?_, foot_sub_perp _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N_plane, plane_sq b u hu, mul_pow]
    rw [rise_sq]
    have hgpos : 0 < golden := by linarith [golden_bounds.1]
    nlinarith [mul_pos hgpos (sub_pos.mpr golden_bounds.2)]
  · rw [hd, hp]
    linarith [golden_bounds.2]
  · rw [hp]
    linarith [golden_bounds.1]
  · rw [hdp, DB_length, NF_length b u hu, mul_div_cancel_right₀ _ hbf.ne']
    ring
  · rw [hdp, DB_length, hnb, mul_pow, BF_sq b u hu, golden_sq]
    ring
  · rw [hdp, AB_length, hnb, mul_pow, BF_sq b u hu, golden_sq]
    ring

/-- Constructions 9–10. On an actual face B,W,F are consecutive and BF is a diagonal. -/
theorem face_side (b u : Point) (hu : height b u = 0)
    (p : Fin 5 → Fin dodeca.count) (hp : Pentagon p) :
    let v := fun a => (vertex dodeca (p a)).val
    chord (v 0) (v 2) = chord b.val (F b u) ∧ chord (v 0) (v 1) = chord b.val (N b u) := by
  dsimp only
  have hdiag := (diagonal_length p hp 0).1
  rw [zero_add] at hdiag
  have hside := (hp.2.2 0 1).mpr (Or.inl (by decide))
  obtain ⟨_, _, _, _, _, _, _, _, hcube⟩ := first_edges b u hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdodeca⟩ := last_edges b u hu
  refine ⟨edgeLength_unique (s := cube) (0 : Fin 8) hdiag hcube, ?_⟩
  rw [chord_comm b.val (N b u)]
  exact hdodeca.2.2 (p 0) (p 1) hside

/-- Theorem 11. The five readings and Euclid's strict inequalities. -/
theorem first_comparison (b u : Point) (hu : height b u = 0) :
    let ad := chord (A b) (D b)
    let cb := chord 0 b.val
    let db := chord (D b) b.val
    let lb := chord (L b u) b.val
    let dp := chord (D b) (P b u)
    ad > cb ∧ cb > db ∧ db > lb ∧ lb > dp ∧
      ad/2 = tetra.refusal ∧ cb/2 = octa.refusal ∧ db/2 = cube.refusal ∧
      lb/2 = icosa.refusal ∧ dp/2 = dodeca.refusal := by
  dsimp only
  rw [AD_length, CB_length, DB_length, LB_length b u hu, DP_length b u hu, inv_root_five_eq]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [root_five_bounds.1]
  · unfold golden
    linarith [root_five_bounds.1]
  · norm_num [refusal]
  · norm_num [refusal]
  · norm_num [refusal]
  · unfold refusal
    ring
  · unfold refusal golden
    ring

end Diagram

end FairCoin.Solid
