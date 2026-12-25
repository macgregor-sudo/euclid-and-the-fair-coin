module

public import EuclidCoin.Definitions

/-!
# Coordinate and averaging identities
The estimates concern all directions, including both endpoints of a diameter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin

/-- The linear extension agrees with integration on its domain. -/
theorem lawOf_apply {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (h : Integrable f μ) : lawOf μ f = ∫ x, f x ∂μ := by
  exact DFunLike.congr_fun (expectation μ).exists_extend.choose_spec (⟨f, h⟩ : integrands μ)

/-- Radial projection away from zero. -/
theorem normalize_val {v : Vec} (hv : 0 < dot v v) :
    (normalize v).val = (Real.sqrt (dot v v))⁻¹ • v := by
  simp [normalize, hv]

/-- The height of a point towards another is symmetric. -/
theorem height_comm (x b : Point) : height x b = height b x := by
  simp only [height, dot, mul_comm]

/-- The height of the pole is one. -/
@[simp] theorem height_self (x : Point) : height x x = 1 := by
  exact x.property

/-- Reversing the pole reverses the height. -/
@[simp] theorem height_antipode (x b : Point) : height x (antipode b) = -height x b := by
  simp [height, dot, antipode]
  ring

/-- Reversing twice restores the pole. -/
@[simp] theorem antipode_antipode (x : Point) : antipode (antipode x) = x := by
  exact Subtype.ext (neg_neg x.val)

/-- Construction 1. The foot lies between the two ends of the diameter. -/
theorem yes_mem (x b : Point) : yes x b ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := x.property
  have hb := b.property
  simp only [Set.mem_Icc, yes, height, dot] at *
  constructor
  · nlinarith [sq_nonneg (x.val 0 + b.val 0), sq_nonneg (x.val 1 + b.val 1),
      sq_nonneg (x.val 2 + b.val 2)]
  · nlinarith [sq_nonneg (x.val 0 - b.val 0), sq_nonneg (x.val 1 - b.val 1),
      sq_nonneg (x.val 2 - b.val 2)]

/-- The yes pole is certain. -/
@[simp] theorem yes_self (x : Point) : yes x x = 1 := by
  norm_num [yes]

/-- Construction 7. The ruler is symmetric in the point and the pole. -/
theorem yes_comm (x b : Point) : yes x b = yes b x := by
  rw [yes, yes, height_comm]

/-- A prescribed no is a yes in the opposite direction. -/
@[simp] theorem yes_antipode (x b : Point) : yes x (antipode b) = 1 - yes x b := by
  rw [yes, height_antipode, yes]
  ring

/-- Proposition 17. Exactly the antipode is excluded. -/
theorem yes_eq_zero_iff (x b : Point) : yes x b = 0 ↔ x = antipode b := by
  constructor
  · intro he
    have hx := x.property
    have hb := b.property
    simp only [yes, height, dot] at he hx hb
    have hsum : (x.val 0 + b.val 0)^2 + (x.val 1 + b.val 1)^2 + (x.val 2 + b.val 2)^2 = 0 := by
      linarith
    apply Subtype.ext
    funext i
    change x.val i = -b.val i
    have h0 := sq_nonneg (x.val 0 + b.val 0)
    have h1 := sq_nonneg (x.val 1 + b.val 1)
    have h2 := sq_nonneg (x.val 2 + b.val 2)
    apply eq_neg_of_add_eq_zero_left
    apply sq_eq_zero_iff.mp
    fin_cases i
    · exact (show (x.val 0 + b.val 0)^2 = 0 by linarith)
    · exact (show (x.val 1 + b.val 1)^2 = 0 by linarith)
    · exact (show (x.val 2 + b.val 2)^2 = 0 by linarith)
  · rintro rfl
    rw [yes_comm, yes_antipode, yes_self, sub_self]

/-- The reading at a fixed pole varies continuously. -/
@[fun_prop] theorem continuous_yes (b : Point) : Continuous fun x => yes x b := by
  have h (i : Fin 3) : Continuous (fun x : Point => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (continuous_const.add (((h 0).mul_const (b.val 0) |>.add
    ((h 1).mul_const (b.val 1))).add ((h 2).mul_const (b.val 2)))).div_const 2

/-- Evaluation of a finite ensemble on an observable. -/
theorem weighted_apply {ι : Type} [Fintype ι] (v : ι → Point) (w : ι → ℝ) (f : Point → ℝ) :
    weighted v w f = ∑ i, w i * f (v i) := by
  simp [weighted, LinearMap.sum_apply]

/-- An equal mixture gives the arithmetic mean. -/
theorem uniform_apply {ι : Type} [Fintype ι] (v : ι → Point) (f : Point → ℝ) :
    uniform v f = (∑ i, f (v i)) / Fintype.card ι := by
  rw [uniform, weighted_apply, ← Finset.mul_sum, div_eq_inv_mul]

/-- Postulate 12 with all tests facing the same pole. -/
theorem prob_replicate (μ : Law) (b : Point) (k : ℕ) :
    prob μ (List.replicate k b) = q μ b k := by
  simp [prob, q, List.map_replicate, List.prod_replicate]

/-- The product in a record is integrable for every finite source measure. -/
theorem record_integrable (μ : Measure Point) [IsFiniteMeasure μ] (bs : List Point) :
    Integrable (fun x => (bs.map (yes x)).prod) μ := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ih.bdd_mul (continuous_yes b).aestronglyMeasurable (c := 1) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (yes_mem x b).1]
    exact (yes_mem x b).2

/-- Postulate 12 for a measure, independently of the extension outside the integral domain. -/
theorem prob_lawOf (μ : Measure Point) [IsFiniteMeasure μ] (bs : List Point) :
    prob (lawOf μ) bs = ∫ x, (bs.map (yes x)).prod ∂μ := by
  exact lawOf_apply μ _ (record_integrable μ bs)

end FairCoin
