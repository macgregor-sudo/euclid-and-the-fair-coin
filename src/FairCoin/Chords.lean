module

public import FairCoin.Basic

/-!
# The diameter scale and the fair coin
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin

/-- The coordinate square sum is nonnegative. -/
theorem dot_self_nonneg (x : Vec) : 0 ≤ dot x x := by
  dsimp [dot]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The scalar product is unchanged by exchanging its arguments. -/
theorem dot_comm (x y : Vec) : dot x y = dot y x := by
  simp only [dot, mul_comm]

/-- The scalar product is additive in its first argument. -/
theorem dot_add_left (x y z : Vec) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply]
  ring

/-- The scalar product is homogeneous in its first argument. -/
theorem dot_smul_left (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtracting two vectors subtracts their signed projections. -/
theorem dot_sub_left (x y z : Vec) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply]
  ring

/-- The scalar product is additive in its second argument. -/
theorem dot_add_right (x y z : Vec) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm x _, dot_add_left, dot_comm y x, dot_comm z x]

/-- The scalar product is homogeneous in its second argument. -/
theorem dot_smul_right (r : ℝ) (x y : Vec) : dot x (r • y) = r * dot x y := by
  rw [dot_comm x _, dot_smul_left, dot_comm y x]

/-- A perpendicular component has zero signed projection onto the axis. -/
theorem foot_sub_perp (x : Vec) (b : Point) : dot (x - foot x b) b.val = 0 := by
  rw [dot_sub_left, foot, dot_smul_left, b.property, mul_one, sub_self]

/-- The scalar product of a vector with itself vanishes only at the origin. -/
private theorem dot_self_eq_zero {x : Vec} : dot x x = 0 ↔ x = 0 := by
  simpa [dotProduct, Fin.sum_univ_three, dot] using (dotProduct_self_eq_zero (v := x))

/-- A unit vector scaled by a real number has squared length equal to its square. -/
private theorem dot_smul_unit (r : ℝ) (b : Point) : dot (r • b.val) (r • b.val) = r ^ 2 := by
  rw [dot_smul_left, dot_smul_right, b.property]
  ring

/-- Chord lengths are nonnegative. -/
theorem chord_nonneg (x y : Vec) : 0 ≤ chord x y := Real.sqrt_nonneg _

/-- Proposition 2. The squared length of a segment is its Euclidean quadratic form. -/
theorem chord_sq (x y : Vec) : chord x y ^ 2 = dot (x - y) (x - y) := by
  exact Real.sq_sqrt (dot_self_nonneg (x - y))

/-- A segment between two points on a unit axis has length equal to their coordinate difference in absolute value. -/
theorem chord_axis (b : Point) (s t : ℝ) :
    chord (s • b.val) (t • b.val) = |s - t| := by
  unfold chord
  rw [← sub_smul, dot_smul_unit, Real.sqrt_sq_eq_abs]

/-- Construction 1. The diameter has length two in units of the radius. -/
theorem diameter (b : Point) : chord (antipode b).val b.val = 2 := by
  calc
    chord (antipode b).val b.val = chord ((-1 : ℝ) • b.val) ((1 : ℝ) • b.val) := by
      simp [antipode]
    _ = 2 := by rw [chord_axis]; norm_num

/-- Construction 1. The foot lies between the poles, at the reading from A. -/
theorem diameter_scale (x b : Point) :
    let a := (antipode b).val
    let h := foot x.val b
    yes x b ∈ Set.Icc (0 : ℝ) 1 ∧
    h = (1 - yes x b) • a + yes x b • b.val ∧
    dot (x.val - h) b.val = 0 ∧
    chord a h / chord a b.val = yes x b ∧
    chord h b.val / chord a b.val = 1 - yes x b := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := yes_mem x b
  have hcoord : dot x.val b.val = 2 * yes x b - 1 := by unfold yes height; ring
  have ha : (antipode b).val = (-1 : ℝ) • b.val := by simp [antipode]
  have hf : foot x.val b = (2 * yes x b - 1) • b.val := by rw [foot, hcoord]
  refine ⟨⟨hlo, hhi⟩, ?_, foot_sub_perp x.val b, ?_, ?_⟩
  · rw [hf, ha, smul_smul, ← add_smul]
    congr 1
    ring
  · rw [diameter, ha, hf, chord_axis, abs_of_nonpos (by linarith)]
    ring
  · have hb : chord ((2 * yes x b - 1) • b.val) b.val = |2 * yes x b - 1 - 1| := by
      simpa only [one_smul] using chord_axis b (2 * yes x b - 1) 1
    rw [diameter, hf, hb, abs_of_nonpos (by linarith)]
    ring

/-- Construction 1. At a pole the perpendicular has length zero. -/
theorem foot_poles (b : Point) :
    foot b.val b = b.val ∧ foot (antipode b).val b = (antipode b).val := by
  have ha : (antipode b).val = (-1 : ℝ) • b.val := by simp [antipode]
  constructor
  · rw [foot, b.property, one_smul]
  · rw [foot, ha, dot_smul_left, b.property, mul_one]

/-- Construction 1. A turn fixing the pole preserves the foot and the reading. -/
theorem scale_turn (x y b : Point) (T : Vec → Vec)
    (hT : ∀ v w, dot (T v) (T w) = dot v w) (hb : T b.val = b.val)
    (hx : T x.val = y.val) : foot x.val b = foot y.val b ∧ yes x b = yes y b := by
  have h := hT x.val b.val
  rw [hx, hb] at h
  simp [foot, yes, height, h]

/-- Proposition 2 and Theorem 6. Normalized squared length for the edge comparison. -/
theorem chord_eq_no (x b : Point) :
    chord x.val b.val ^ 2 / 4 = 1 - yes x b := by
  have hx := x.property
  have hb := b.property
  rw [chord_sq]
  simp only [yes, height, dot, Pi.sub_apply] at hx hb ⊢
  nlinarith

/-- Reversing the endpoints preserves length. -/
theorem chord_comm (x y : Vec) : chord x y = chord y x := by
  apply (sq_eq_sq₀ (chord_nonneg x y) (chord_nonneg y x)).mp
  simp only [chord_sq, dot, Pi.sub_apply]
  ring

/-- Proposition 2. Each square on a chord equals the corresponding rectangle. -/
theorem chord_rectangles (x b : Point) :
    let a := (antipode b).val
    let h := foot x.val b
    chord a x.val ^ 2 = chord a b.val * chord a h ∧
    chord b.val x.val ^ 2 = chord a b.val * chord h b.val := by
  dsimp only
  obtain ⟨_, _, _, hleft, hright⟩ := diameter_scale x b
  have hxa := chord_eq_no x (antipode b)
  have hxb := chord_eq_no x b
  rw [yes_antipode] at hxa
  rw [diameter] at hleft hright ⊢
  constructor
  · rw [chord_comm (antipode b).val x.val]
    linarith
  · rw [chord_comm b.val x.val]
    linarith

/-- Lemma 5. There is a common unit perpendicular even on the axis. -/
theorem common_perp (m b : Vec) :
    ∃ u : Point, dot m u.val = 0 ∧ dot b u.val = 0 := by
  let L : Vec →ₗ[ℝ] ℝ × ℝ := (dotProductBilin ℝ ℝ m).prod (dotProductBilin ℝ ℝ b)
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ Vec := by
    rw [Module.finrank_prod, Module.finrank_pi]
    norm_num
  obtain ⟨v, hv, hvne⟩ := L.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have heq := LinearMap.mem_ker.mp hv
  have hm : dot m v = 0 := by
    have h := congrArg Prod.fst heq
    change m ⬝ᵥ v = 0 at h
    simpa [dotProduct, Fin.sum_univ_three, dot] using h
  have hb : dot b v = 0 := by
    have h := congrArg Prod.snd heq
    change b ⬝ᵥ v = 0 at h
    simpa [dotProduct, Fin.sum_univ_three, dot] using h
  have hp : 0 < dot v v :=
    lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dot_self_eq_zero.mp hvne))
  refine ⟨normalize v, ?_, ?_⟩
  · rw [normalize_val hp, dot_smul_right, hm, mul_zero]
  · rw [normalize_val hp, dot_smul_right, hb, mul_zero]

/-- Adding a perpendicular radius completes a vector of length at most one to a sphere point. -/
private theorem complete_radius (m : Vec) (u : Point) (r : ℝ)
    (hm : dot m u.val = 0) (hr : r ^ 2 = 1 - dot m m) :
    dot (m + r • u.val) (m + r • u.val) = 1 := by
  rw [dot_add_left, dot_add_right m, dot_add_right (r • u.val),
    dot_smul_right r m, dot_smul_left r u.val m, dot_comm u.val m,
    dot_smul_unit, hm, hr]
  ring

/-- Construction 1 and Lemma 5. Every permitted reading occurs at every pole. -/
theorem reading_exists (b : Point) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Point, yes x b = t := by
  let s := 2 * t - 1
  let m := s • b.val
  obtain ⟨u, hmu, hbu⟩ := common_perp m b.val
  have hslo : -1 ≤ s := by dsimp [s]; linarith [ht.1]
  have hshi : s ≤ 1 := by dsimp [s]; linarith [ht.2]
  have hm : 0 ≤ 1 - dot m m := by
    rw [show dot m m = s ^ 2 from dot_smul_unit s b]
    nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith) (show 0 ≤ 1 + s by linarith)]
  let r := Real.sqrt (1 - dot m m)
  let x : Point := ⟨m + r • u.val, complete_radius m u r hmu (Real.sq_sqrt hm)⟩
  refine ⟨x, ?_⟩
  change (1 + dot (m + r • u.val) b.val) / 2 = t
  rw [dot_add_left, dot_smul_left r, dot_comm u.val b.val, hbu, mul_zero, add_zero]
  dsimp [m]
  rw [dot_smul_left, b.property, mul_one]
  dsimp [s]
  ring

/-- Lemma 5. A horizontal chord shares the midpoint of the given chord. -/
theorem horizontal_chord (x y b : Point) :
    ∃ c d : Point, x.val + y.val = c.val + d.val ∧
      yes c b = (yes x b + yes y b) / 2 ∧
      yes d b = (yes x b + yes y b) / 2 ∧ (x ≠ y → c ≠ d) := by
  let m := (1 / 2 : ℝ) • (x.val + y.val)
  have hdefect : 4 * (1 - dot m m) = dot (x.val - y.val) (x.val - y.val) := by
    have hx := x.property
    have hy := y.property
    dsimp [m]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] at hx hy ⊢
    nlinarith
  have hm : 0 ≤ 1 - dot m m := by
    linarith [dot_self_nonneg (x.val - y.val)]
  obtain ⟨u, hmu, hbu⟩ := common_perp m b.val
  let r := Real.sqrt (1 - dot m m)
  have hr : r ^ 2 = 1 - dot m m := Real.sq_sqrt hm
  let c : Point := ⟨m + r • u.val, complete_radius m u r hmu hr⟩
  let d : Point := ⟨m + (-r) • u.val, complete_radius m u (-r) hmu (by rw [neg_sq, hr])⟩
  have hyes (a : ℝ) :
      (1 + dot (m + a • u.val) b.val) / 2 = (yes x b + yes y b) / 2 := by
    rw [dot_add_left, dot_smul_left a, dot_comm u.val b.val, hbu, mul_zero, add_zero]
    dsimp [m, yes, height]
    rw [dot_smul_left, dot_add_left]
    ring
  refine ⟨c, d, ?_, hyes r, hyes (-r), ?_⟩
  · funext i
    change x.val i + y.val i = (1 / 2 * (x.val i + y.val i) + r * u.val i) +
      (1 / 2 * (x.val i + y.val i) + -r * u.val i)
    ring
  · intro hxy hcd
    have he := congrArg (fun z : Point => dot z.val u.val) hcd
    change dot (m + r • u.val) u.val = dot (m + (-r) • u.val) u.val at he
    simp only [dot_add_left, dot_smul_left, u.property, mul_one] at he
    have hz : r = 0 := by linarith
    rw [hz] at hr
    have hv : x.val - y.val = 0 := dot_self_eq_zero.mp (by nlinarith)
    exact hxy (Subtype.ext (sub_eq_zero.mp hv))

/-- Lemma 5. Equal chances at the two horizontal ends give the midpoint equation.
The argument needs only the equal-midpoint postulate once the function f is given. -/
theorem midpoint_chance (b : Point) (f : ℝ → ℝ) (hc : FairChords b f)
    (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f ((s + t) / 2) = (f s + f t) / 2 := by
  obtain ⟨x, hx⟩ := reading_exists b s hs
  obtain ⟨y, hy⟩ := reading_exists b t ht
  obtain ⟨c, d, hsum, hcr, hdr, _⟩ := horizontal_chord x y b
  have h := hc x y c d hsum
  rw [hcr, hdr, hx, hy] at h
  linarith

/-- Theorem 6, Jensen's bounded midpoint theorem on the diameter. For each pole the
identity is the only function f on the scale that satisfies the two postulates. -/
theorem test_iff (b : Point) (f : ℝ → ℝ) :
    IsTest f ∧ FairChords b f ↔ Set.EqOn f id (Set.Icc 0 1) := by
  constructor
  · rintro ⟨⟨hf, hzero, hone⟩, hc⟩
    let errors := (fun t : ℝ => |f t - t|) '' Set.Icc 0 1
    have hne : errors.Nonempty := ⟨_, 0, ⟨le_refl 0, zero_le_one⟩, rfl⟩
    have hbounded : BddAbove errors := ⟨1, by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨hlo, hhi⟩ := hf ht
      exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hsup (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |f t - t| ≤ sSup errors :=
      le_csSup hbounded ⟨t, ht, rfl⟩
    have hshrink (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |f t - t| ≤ sSup errors / 2 := by
      by_cases h : t ≤ 1 / 2
      · have ht' : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        have he := midpoint_chance b f hc 0 (2 * t) ⟨le_refl 0, zero_le_one⟩ ht'
        rw [show (0 + 2 * t) / 2 = t by ring, hzero] at he
        rw [show f t - t = (f (2 * t) - 2 * t) / 2 by linarith, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (hsup _ ht') (by norm_num)
      · have ht' : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        have he := midpoint_chance b f hc 1 (2 * t - 1) ⟨zero_le_one, le_refl 1⟩ ht'
        rw [show (1 + (2 * t - 1)) / 2 = t by ring, hone] at he
        rw [show f t - t = (f (2 * t - 1) - (2 * t - 1)) / 2 by linarith, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (hsup _ ht') (by norm_num)
    have hbound : sSup errors ≤ sSup errors / 2 := csSup_le hne (by
      rintro _ ⟨t, ht, rfl⟩
      exact hshrink t ht)
    intro t ht
    change f t = t
    have h := hsup t ht
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  · intro h
    have hf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t = t := h ht
    refine ⟨⟨?_, hf 0 ⟨le_refl 0, zero_le_one⟩, hf 1 ⟨zero_le_one, le_refl 1⟩⟩, ?_⟩
    · intro t ht
      rw [hf t ht]
      exact ht
    · intro x y c d hsum
      rw [hf _ (yes_mem x b), hf _ (yes_mem y b), hf _ (yes_mem c b), hf _ (yes_mem d b)]
      simp only [yes, height]
      have he := congrArg (fun v : Vec => dot v b.val) hsum
      simp only [dot_add_left] at he
      linarith

/-- Lemma 5. Every closed dyadic subinterval is preserved, including both ends. -/
theorem dyadic_chance (b : Point) (f : ℝ → ℝ) (hf : IsTest f) (hc : FairChords b f)
    (m j : ℕ) (hj : j < 2 ^ m) :
    let cell := Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m)
    Set.MapsTo f cell cell := by
  dsimp only
  have hupper : ((j : ℝ) + 1) / 2 ^ m ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).2
    rw [one_mul]
    exact_mod_cast (Nat.succ_le_iff.mpr hj)
  have hcell := Set.Icc_subset_Icc
    (show 0 ≤ (j : ℝ) / 2 ^ m by positivity) hupper
  intro t ht
  have he : f t = t := (test_iff b f).mp ⟨hf, hc⟩ (hcell ht)
  rwa [he]

/-- Theorem 6. Each chance is a length ratio and an area ratio. -/
theorem two_chances (b : Point) (f : ℝ → ℝ) (hf : IsTest f) (hc : FairChords b f)
    (x : Point) :
    let a := (antipode b).val
    let h := foot x.val b
    let p := f (yes x b)
    p = chord a h / chord a b.val ∧
    p = chord a x.val ^ 2 / chord a b.val ^ 2 ∧
    1 - p = chord h b.val / chord a b.val ∧
    1 - p = chord b.val x.val ^ 2 / chord a b.val ^ 2 := by
  dsimp only
  have hfyes : f (yes x b) = yes x b := (test_iff b f).mp ⟨hf, hc⟩ (yes_mem x b)
  obtain ⟨_, _, _, hleft, hright⟩ := diameter_scale x b
  obtain ⟨hlsq, hrsq⟩ := chord_rectangles x b
  rw [hfyes, diameter]
  rw [diameter] at hleft hright hlsq hrsq
  exact ⟨hleft.symm, by linarith, hright.symm, by linarith⟩

/-- Construction 7. The mark on [0,1] belongs to AH or to its complement.
Exchanging the chosen point and the test pole preserves both chances. -/
theorem ruler (x b : Point) :
    volume.real (Set.Icc 0 (yes x b)) = yes x b ∧
    volume.real (Set.Ioc (yes x b) 1) = 1 - yes x b ∧
    yes x b = yes b x ∧ 1 - yes x b = 1 - yes b x := by
  obtain ⟨hlo, hhi⟩ := yes_mem x b
  rw [Real.volume_real_Icc_of_le hlo, Real.volume_real_Ioc_of_le hhi, sub_zero]
  exact ⟨rfl, rfl, yes_comm x b, congrArg (1 - ·) (yes_comm x b)⟩

/-- Example 13. One coin toss chooses a single endpoint for every copy. -/
def coin (x y : Point) : Law := uniform ![x, y]

/-- A repeated test on a two-point coin gives the average of the powers. -/
private theorem coin_q (x y b : Point) (k : ℕ) :
    q (coin x y) b k = (yes x b ^ k + yes y b ^ k) / 2 := by
  rw [q, coin, uniform_apply, Fin.sum_univ_two]
  simp

/-- Example 13. All one-test chances agree. Two aligned tests distinguish the coins. -/
theorem two_diameters (b c : Point) (hc : height c b = 0) :
    let poles := coin (antipode b) b
    let equator := coin c (antipode c)
    (∀ z : Point, q poles z 1 = 1 / 2 ∧ q equator z 1 = 1 / 2) ∧
    q poles b 2 = 1 / 2 ∧ q equator b 2 = 1 / 4 := by
  dsimp only
  have hanti (x z : Point) : yes (antipode x) z = 1 - yes x z := by
    rw [yes_comm (antipode x) z, yes_antipode, yes_comm z x]
  refine ⟨fun z => ?_, ?_, ?_⟩
  · simp only [coin_q, pow_one, hanti]
    constructor <;> ring
  · simp [coin_q, hanti]
  · have he : yes c b = 1 / 2 := by simp [yes, hc]
    rw [coin_q, hanti, he]
    norm_num

/-- After Example 13. Orthogonal projection preserves the midpoint. -/
theorem shadow_midpoint (x y b : Point) :
    foot ((1 / 2 : ℝ) • (x.val + y.val)) b =
      (1 / 2 : ℝ) • (foot x.val b + foot y.val b) := by
  simp only [foot, dot_smul_left, dot_add_left, smul_add, smul_smul, add_smul]

/-- After Example 13. The first two chances locate the shadow's midpoint
and determine its length in units of the diameter. -/
theorem chord_shadow (x y b : Point) :
    let s := yes x b
    let t := yes y b
    let p := q (coin x y) b 1
    let r := q (coin x y) b 2
    let m := foot ((1 / 2 : ℝ) • (x.val + y.val)) b
    p = (s + t) / 2 ∧
    p = chord (antipode b).val m / 2 ∧
    r = (s ^ 2 + t ^ 2) / 2 ∧
    r - p ^ 2 = ((s - t) / 2) ^ 2 ∧
    r - p ^ 2 = (chord m (foot y.val b) / 2) ^ 2 ∧
    chord (foot x.val b) (foot y.val b) / 2 = 2 * Real.sqrt (r - p ^ 2) := by
  let s := yes x b
  let t := yes y b
  have hx : dot x.val b.val = 2 * s - 1 := by dsimp [s, yes, height]; ring
  have hy : dot y.val b.val = 2 * t - 1 := by dsimp [t, yes, height]; ring
  have hm : foot ((1 / 2 : ℝ) • (x.val + y.val)) b = (s + t - 1) • b.val := by
    rw [foot, dot_smul_left, dot_add_left, hx, hy]
    congr 1
    ring
  have ha : (antipode b).val = (-1 : ℝ) • b.val := by simp [antipode]
  have hvar : (s ^ 2 + t ^ 2) / 2 - ((s + t) / 2) ^ 2 = ((s - t) / 2) ^ 2 := by ring
  dsimp only
  change q (coin x y) b 1 = (s + t) / 2 ∧ _ ∧ q (coin x y) b 2 = (s ^ 2 + t ^ 2) / 2 ∧ _
  simp only [coin_q, pow_one]
  refine ⟨rfl, ?_, rfl, hvar, ?_, ?_⟩
  · rw [ha, hm, chord_axis, abs_of_nonpos (by linarith [(yes_mem x b).1, (yes_mem y b).1])]
    ring
  · rw [hvar, hm, foot, hy, chord_axis]
    simp only [div_pow, sq_abs]
    ring
  · rw [hvar, Real.sqrt_sq_eq_abs, foot, foot, hx, hy, chord_axis,
      show 2 * s - 1 - (2 * t - 1) = 2 * (s - t) by ring, abs_mul, abs_div]
    norm_num
    ring

end FairCoin
