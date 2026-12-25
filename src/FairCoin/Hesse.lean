module

public import FairCoin.CutMoments

/-!
# Three trines of qutrits and their average projectors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin.Qutrit

open MeasureTheory Set
open scoped ENNReal Kronecker Matrix Matrix.Norms.Elementwise ComplexConjugate

/-- Construction 33. The rank-one matrix xx† in the fixed ambient coordinates. -/
def proj (x : UnitVec) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec x.val.ofLp (fun i => conj (x.val i))

/-- Construction 33. Every label has mass one ninth, and the law has mass one. -/
theorem ensemble_probability (B : Frame) : IsProbabilityMeasure (ensemble B) := by
  constructor
  norm_num [ensemble, smul_apply, sum_apply, Fintype.card_prod]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- The inner products of an orthonormal basis are the Kronecker deltas. -/
private theorem frame_inner (B : Frame) (i j : Fin 3) :
    inner ℂ (B i) (B j) = if i = j then 1 else 0 := by
  split
  · next h => subst j; simp [inner_self_eq_norm_sq_to_K, B.norm_eq_one]
  · exact B.orthonormal.inner_eq_zero ‹i ≠ j›

/-- The cube root has unit modulus. -/
private theorem omega_normSq : Complex.normSq omega = 1 := by
  rw [Complex.normSq_apply]
  dsimp [omega]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Conjugation interchanges the two nontrivial cube roots. -/
private theorem omega_sq : omega ^ 2 = conj omega := by
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, omega]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two, Complex.mul_im, omega]
    ring

/-- The squared modulus of the sum of two unit phases in a trine. -/
private theorem trine_normSq (p q : Fin 3) :
    Complex.normSq (1 + conj (omega ^ q.val) * omega ^ p.val) =
      if p = q then 4 else 1 := by
  have hwc : omega * conj omega = 1 := by rw [Complex.mul_conj, omega_normSq, Complex.ofReal_one]
  have hcw : conj omega * omega = 1 := by simpa [mul_comm] using hwc
  have hw : Complex.normSq (1 + omega) = 1 := by
    rw [Complex.normSq_apply]
    simp [omega, Complex.add_re, Complex.add_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hc : Complex.normSq (1 + conj omega) = 1 := by
    rw [← map_one (starRingEnd ℂ), ← map_add, Complex.normSq_conj, hw]
  have hcc : conj omega * conj omega = omega := by
    rw [← map_mul, ← pow_two, omega_sq]
    simp
  have hww : omega * omega = conj omega := by rw [← pow_two, omega_sq]
  fin_cases p <;> fin_cases q <;>
    norm_num [omega_sq, hwc, hcw, hcc, hww, hw, hc, Complex.normSq_ofNat]

/-- Each phase appearing in the construction has unit modulus. -/
private theorem phase_normSq (p : Fin 3) : Complex.normSq (omega ^ p.val) = 1 := by
  rw [← Complex.sq_norm, norm_pow, ← pow_mul, Nat.mul_comm, pow_mul, Complex.sq_norm,
    omega_normSq, one_pow]

/-- The normalizing coefficient has squared modulus one half. -/
private theorem hesse_scale_normSq : Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← mul_inv, ← pow_two,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Taking an inner product of two normalized differences contributes a factor 1/4. -/
private theorem hesse_inner_normSq (B : Frame) (i j p q : Fin 3) :
    born (hesse B (i, p)) (hesse B (j, q)) =
      1 / 4 * Complex.normSq
        (inner ℂ (B (j + 1) - omega ^ q.val • B (j + 2))
          (B (i + 1) - omega ^ p.val • B (i + 2))) := by
  unfold born
  change ‖inner ℂ (((Real.sqrt 2 : ℂ)⁻¹) • _) (((Real.sqrt 2 : ℂ)⁻¹) • _)‖ ^ 2 = _
  rw [inner_smul_left, inner_smul_right, Complex.sq_norm, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_mul, hesse_scale_normSq]
  ring


/-- Construction 33. The three trines from Zhu (2015), equations (2) and (8),
have transition probability one quarter between distinct labels. -/
theorem hesse_overlap (B : Frame) (l m : Label) :
    born (hesse B l) (hesse B m) = if l = m then 1 else 1 / 4 := by
  rcases l with ⟨i, p⟩
  rcases m with ⟨j, q⟩
  rw [hesse_inner_normSq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, frame_inner]
  by_cases hij : i = j
  · subst j
    have hne : i + 1 ≠ i + 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (add_left_cancel h)
    simp only [↓reduceIte, hne, Ne.symm hne, mul_zero, mul_one, sub_zero, zero_sub,
      mul_neg, sub_neg_eq_add, Prod.mk.injEq, true_and]
    rw [mul_comm (omega ^ p.val)]
    rw [trine_normSq]
    split <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp_all [phase_normSq, omega_normSq, Complex.normSq_conj]


/-- Construction 33. All three vertices of a given trine occupy one midpoint. -/
theorem hesse_midpoint (B : Frame) (l : Label) (i : Fin 3) :
    pop B (hesse B l) i = if i = l.1 then 0 else 1 / 2 := by
  rcases l with ⟨j, q⟩
  change ‖inner ℂ (B i) (((Real.sqrt 2 : ℂ)⁻¹) •
    (B (j + 1) - omega ^ q.val • B (j + 2)))‖ ^ 2 = _
  rw [inner_smul_right, Complex.sq_norm, Complex.normSq_mul, hesse_scale_normSq]
  simp only [inner_sub_right, inner_smul_right, frame_inner]
  fin_cases i <;> fin_cases j <;> norm_num [phase_normSq]


/-- Integrating over the ensemble is the arithmetic mean over its labels. -/
private theorem integral_ensemble {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (B : Frame) (f : UnitVec → G) :
    (∫ x, f x ∂ensemble B) = (1 / 9 : ℝ) • ∑ l, f (hesse B l) := by
  rw [ensemble, integral_smul_measure, integral_finsetSum_measure]
  · simp [ENNReal.toReal_inv, one_div]
  · intro l _
    exact integrable_dirac (by simp)

/-- The diagonal term contributes one and the eight other terms contribute `(1/4)^k`. -/
private theorem repeated_ensemble (B : Frame) (l : Label) (k : ℕ) :
    repeated (ensemble B) (hesse B l) k = (1 + 8 * (1 / 4 : ℝ) ^ k) / 9 := by
  classical
  rw [repeated, integral_ensemble,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ l), hesse_overlap, ite_eq_left rfl, one_pow]
  have h : ∑ m ∈ (Finset.univ : Finset Label).erase l, born (hesse B m) (hesse B l) ^ k =
      8 * (1 / 4 : ℝ) ^ k := by
    calc
      _ = ∑ _m ∈ (Finset.univ : Finset Label).erase l, (1 / 4 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hesse_overlap, ite_eq_right (Finset.ne_of_mem_erase hm)]
      _ = _ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ l), Fintype.card_prod]
  rw [h, smul_eq_mul]
  ring

/-- The scalar product of coordinate vectors recovers the ambient Hermitian pairing. -/
private theorem dot_conj_eq_inner (x y : E) :
    x.ofLp ⬝ᵥ (fun i => conj (y.ofLp i)) = inner ℂ y x := by
  simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply]

/-- Rank-one matrices are Hermitian. -/
private theorem proj_hermitian (x : UnitVec) : (proj x)ᴴ = proj x := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- A rank-one projector of a unit vector has unit trace. -/
private theorem trace_proj (x : UnitVec) : (proj x).trace = 1 := by
  rw [proj, Matrix.trace_vecMulVec, dot_conj_eq_inner, inner_self_eq_norm_sq_to_K,
    mem_sphere_zero_iff_norm.mp x.property]
  norm_num

/-- The trace of the product of two rank-one matrices is the Born probability. -/
private theorem trace_proj_mul (x y : UnitVec) :
    (proj x * proj y).trace = (born x y : ℂ) := by
  simp only [proj, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul]
  rw [dot_conj_eq_inner]
  have h : (fun i => conj (x.val i)) ⬝ᵥ y.val.ofLp = inner ℂ x.val y.val := by
    rw [dotProduct_comm, dot_conj_eq_inner]
  rw [h, smul_eq_mul, ← inner_conj_symm, mul_comm, Complex.mul_conj, born, Complex.sq_norm]

/-- Squared amplitudes and projector entries are continuous on the unit sphere. -/
private theorem continuous_born (b : UnitVec) : Continuous fun x => born x b := by
  unfold born
  fun_prop

/-- The projector field is continuous in every matrix entry. -/
private theorem continuous_proj : Continuous proj := by
  apply continuous_matrix
  intro i j
  simp only [proj, Matrix.vecMulVec_apply]
  let U := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ))
  have h (k : Fin 3) : Continuous fun x : UnitVec => x.val.ofLp k :=
    (continuous_apply k).comp (U.continuous.comp continuous_subtype_val)
  exact (h i).mul (Complex.continuous_conj.comp (h j))

/-- Continuity on the compact sphere gives integrability under finite source measures. -/
private theorem sphere_integrable {G : Type*} [NormedAddCommGroup G]
    {μ : Measure UnitVec} [IsFiniteMeasure μ] {f : UnitVec → G} (hf : Continuous f) :
    Integrable f μ := by
  let : CompactSpace UnitVec := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A trace pairing is a continuous linear functional of the first matrix. -/
private theorem trace_integral_mul {n : Type*} [Fintype n] [DecidableEq n]
    {μ : Measure UnitVec} {f : UnitVec → Matrix n n ℂ} (hf : Integrable (fun x (i j : n) => f x i j) μ)
    (A : Matrix n n ℂ) :
    ((∫ x, f x ∂μ) * A).trace = ∫ x, (f x * A).trace ∂μ := by
  let L := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ A))
  exact (L.integral_comp_comm hf).symm

/-- Averages of Hermitian matrix fields are Hermitian. -/
private theorem integral_hermitian {n : Type*} [Fintype n] {μ : Measure UnitVec}
    {f : UnitVec → Matrix n n ℂ}
    (hf : Integrable (fun x (i j : n) => f x i j) μ) (h : ∀ x, (f x)ᴴ = f x) :
    (∫ x, f x ∂μ)ᴴ = ∫ x, f x ∂μ := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    (LinearEquiv.toLinearMap
      (show Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ from Matrix.conjTransposeLinearEquiv n n ℝ ℂ))
  calc
    _ = ∫ x, (f x)ᴴ ∂μ := (L.integral_comp_comm hf).symm
    _ = _ := by simp only [h]

/-- An integral of a real-valued pairing can also be taken in complex scalars. -/
private theorem ofReal_integral {μ : Measure UnitVec} {f : UnitVec → ℝ} (hf : Integrable f μ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ :=
  (Complex.ofRealCLM.integral_comp_comm hf).symm

open scoped ComplexOrder in
/-- Two Hermitian matrices agree when the trace of their squared difference is zero. -/
private theorem eq_of_trace_gap {n : Type*} [Fintype n] {A C : Matrix n n ℂ}
    (hA : Aᴴ = A) (hC : Cᴴ = C)
    (h : (A * A).trace - 2 * (A * C).trace + (C * C).trace = 0) : A = C := by
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub, hA, hC, sub_mul, mul_sub, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm C A]
  linear_combination h

/-- A trace pairing with a single projector integrates the associated probability. -/
private theorem trace_average_proj {μ : Measure UnitVec} [IsFiniteMeasure μ] (b : UnitVec) :
    ((∫ x, proj x ∂μ) * proj b).trace = ((∫ x, born x b ∂μ : ℝ) : ℂ) := by
  rw [trace_integral_mul (sphere_integrable continuous_proj), ofReal_integral
    (sphere_integrable (continuous_born b))]
  simp only [trace_proj_mul]

/-- The traces of products of basis projectors are the Kronecker deltas. -/
private theorem trace_axes_mul (B : Frame) (i j : Fin 3) :
    (proj (axis B i) * proj (axis B j)).trace = if i = j then 1 else 0 := by
  rw [trace_proj_mul]
  change ((‖inner ℂ (B j) (B i)‖ ^ 2 : ℝ) : ℂ) = _
  rw [frame_inner]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The summed projectors of an orthonormal basis give the identity. -/
private theorem sum_axes_proj (B : Frame) : (∑ i, proj (axis B i)) = 1 := by
  let S := ∑ i, proj (axis B i)
  have hS : Sᴴ = S := by simp [S, Matrix.conjTranspose_sum, proj_hermitian]
  have htr : S.trace = 3 := by simp [S, Matrix.trace_sum, trace_proj]
  have htr₂ : (S * S).trace = 3 := by
    simp [S, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, trace_axes_mul]
  apply eq_of_trace_gap hS Matrix.conjTranspose_one
  rw [htr₂, mul_one, htr, one_mul, Matrix.trace_one]
  norm_num

/-- Construction 33. The average state equals the uniform basis average and I/3. -/
theorem hesse_average (B : Frame) :
    (∫ x, proj x ∂ensemble B) = (1 / 3 : ℂ) • (∑ i, proj (axis B i)) ∧
    (∫ x, proj x ∂ensemble B) = (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  let A := ∫ x, proj x ∂ensemble B
  let C := (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let : IsProbabilityMeasure (ensemble B) := ensemble_probability B
  have hproj := sphere_integrable (μ := ensemble B) continuous_proj
  have htrace : A.trace = 1 := by
    rw [← mul_one A, trace_integral_mul hproj]
    simp [trace_proj]
  have htest (l : Label) : (A * proj (hesse B l)).trace = 1 / 3 := by
    rw [trace_average_proj]
    have h := repeated_ensemble B l 1
    norm_num [repeated] at h
    rw [h]
    norm_num
  have htrace₂ : (A * A).trace = 1 / 3 := by
    rw [trace_integral_mul hproj, integral_ensemble]
    simp_rw [Matrix.trace_mul_comm _ A, htest]
    norm_num [Fintype.card_prod, smul_eq_mul]
  have hC : Cᴴ = C := by
    simp [C, Matrix.conjTranspose_smul]
  have hAC : A = C := by
    apply eq_of_trace_gap (A := A) (C := C) (integral_hermitian hproj proj_hermitian) hC
    rw [htrace₂]
    simp [C, Matrix.trace_smul, Matrix.trace_one, htrace, smul_eq_mul]
    norm_num
  rw [sum_axes_proj]
  exact ⟨hAC, hAC⟩

/-- Example 34. Average state of two copies from a single random source vector. -/
def rho₂ (μ : Measure UnitVec) : Matrix Label Label ℂ :=
  ∫ x, proj x ⊗ₖ proj x ∂μ

/-- Each entry of the two-copy matrix is a product of two projector entries. -/
private theorem continuous_proj_two : Continuous fun x => proj x ⊗ₖ proj x := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.kroneckerMap_apply]
  have h (a b : Fin 3) : Continuous fun x => proj x a b :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_proj)
  exact (h i.1 j.1).mul (h i.2 j.2)

/-- Taking two copies preserves Hermitian symmetry. -/
private theorem proj_two_hermitian (x : UnitVec) : (proj x ⊗ₖ proj x)ᴴ = proj x ⊗ₖ proj x := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have h (a b : Fin 3) : star (proj x b a) = proj x a b := congrFun₂ (proj_hermitian x) a b
  rw [h, h]

/-- The pairing of two tensor projectors factors into single-copy pairings. -/
private theorem trace_two_mul (x : UnitVec) (A C : Matrix (Fin 3) (Fin 3) ℂ) :
    ((proj x ⊗ₖ proj x) * (A ⊗ₖ C)).trace = (proj x * A).trace * (proj x * C).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The trace pairing with a repeated test is its second probability moment. -/
private theorem trace_rho_repeated {μ : Measure UnitVec} [IsFiniteMeasure μ] (b : UnitVec) :
    (rho₂ μ * (proj b ⊗ₖ proj b)).trace = (repeated μ b 2 : ℂ) := by
  have hf : Integrable (fun x => born x b ^ 2) μ :=
    sphere_integrable (μ := μ) ((continuous_born b).pow 2)
  rw [rho₂, trace_integral_mul (sphere_integrable continuous_proj_two), repeated, ofReal_integral hf]
  simp only [trace_two_mul, trace_proj_mul, pow_two, Complex.ofReal_mul]

/-- Example 34. Equality as matrices includes entangled measurements on two copies.
The proof expands the squared Hilbert–Schmidt distance directly using the second moments.
The design criterion cited in the paper is Roy and Scott (2007), Theorem 2.3. -/
theorem hesse_two_copy (B : Frame) : rho₂ (ensemble B) = rho₂ haar := by
  let : IsProbabilityMeasure (ensemble B) := ensemble_probability B
  let : IsProbabilityMeasure haar := haar_probability
  let H := rho₂ (ensemble B)
  let U := rho₂ haar
  have hH := sphere_integrable (μ := ensemble B) continuous_proj_two
  have hU := sphere_integrable (μ := haar) continuous_proj_two
  have hu (b : UnitVec) : (U * (proj b ⊗ₖ proj b)).trace = 1 / 6 := by
    change (rho₂ haar * _).trace = _
    rw [trace_rho_repeated, repeated_haar]
    norm_num
  have hh (l : Label) : (H * (proj (hesse B l) ⊗ₖ proj (hesse B l))).trace = 1 / 6 := by
    change (rho₂ (ensemble B) * _).trace = _
    rw [trace_rho_repeated, repeated_ensemble]
    norm_num
  have huu : (U * U).trace = 1 / 6 := by
    change ((∫ x, proj x ⊗ₖ proj x ∂haar) * U).trace = _
    rw [trace_integral_mul hU]
    simp_rw [Matrix.trace_mul_comm _ U, hu]
    simp
  have hhu : (H * U).trace = 1 / 6 := by
    change ((∫ x, proj x ⊗ₖ proj x ∂ensemble B) * U).trace = _
    rw [trace_integral_mul hH]
    simp_rw [Matrix.trace_mul_comm _ U, hu]
    simp
  have hhh : (H * H).trace = 1 / 6 := by
    change ((∫ x, proj x ⊗ₖ proj x ∂ensemble B) * H).trace = _
    rw [trace_integral_mul hH, integral_ensemble]
    simp_rw [Matrix.trace_mul_comm _ H, hh]
    norm_num [Fintype.card_prod, smul_eq_mul]
  apply eq_of_trace_gap (A := H) (C := U)
    (integral_hermitian hH proj_two_hermitian) (integral_hermitian hU proj_two_hermitian)
  rw [hhh, hhu, huu]
  norm_num

/-- An answer is represented by the test projector or its rank-two complement. -/
private def effect (t : UnitVec × Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  if t.2 then proj t.1 else 1 - proj t.1

/-- Pairing with an outcome effect gives its conditional probability. -/
private theorem trace_effect (x : UnitVec) (t : UnitVec × Bool) :
    (proj x * effect t).trace = (factor x t : ℂ) := by
  rcases t with ⟨b, yes⟩
  cases yes <;> simp [effect, factor, Matrix.mul_sub, Matrix.trace_sub, trace_proj_mul, trace_proj]

/-- Conditional probabilities for both answers are continuous. -/
private theorem continuous_factor (t : UnitVec × Bool) : Continuous fun x => factor x t := by
  rcases t with ⟨b, yes⟩
  cases yes
  · exact continuous_const.sub (continuous_born b)
  · exact continuous_born b

/-- Consuming one copy amounts to pairing the second with the identity. -/
private theorem chance_one_trace {μ : Measure UnitVec} [IsFiniteMeasure μ] (t : UnitVec × Bool) :
    (chance μ [t] : ℂ) = (rho₂ μ * (effect t ⊗ₖ 1)).trace := by
  rw [rho₂, trace_integral_mul (sphere_integrable continuous_proj_two)]
  simp only [chance, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [ofReal_integral (sphere_integrable (continuous_factor t))]
  simp only [trace_two_mul, trace_effect, mul_one, trace_proj]

/-- Each outcome pair is the trace pairing with the tensor of its two effects. -/
private theorem chance_two_trace {μ : Measure UnitVec} [IsFiniteMeasure μ] (t s : UnitVec × Bool) :
    (chance μ [t, s] : ℂ) = (rho₂ μ * (effect t ⊗ₖ effect s)).trace := by
  rw [rho₂, trace_integral_mul (sphere_integrable continuous_proj_two)]
  simp only [chance, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hf : Integrable (fun x => factor x t * factor x s) μ :=
    sphere_integrable ((continuous_factor t).mul (continuous_factor s))
  rw [ofReal_integral hf]
  simp only [trace_two_mul, trace_effect, Complex.ofReal_mul]

/-- Example 34. Every binary record in arbitrary directions through length two agrees,
by the 2-design property of the Hesse configuration. -/
theorem hesse_agree (B : Frame) (r : Record) (hr : r.length ≤ 2) :
    chance (ensemble B) r = chance haar r := by
  let : IsProbabilityMeasure (ensemble B) := ensemble_probability B
  let : IsProbabilityMeasure haar := haar_probability
  rcases r with _ | ⟨t, _ | ⟨s, _ | ⟨u, r⟩⟩⟩
  · simp [chance]
  · apply Complex.ofReal_injective
    rw [chance_one_trace, chance_one_trace, hesse_two_copy]
  · apply Complex.ofReal_injective
    rw [chance_two_trace, chance_two_trace, hesse_two_copy]
  · simp at hr

/-- Example 34. Every Hesse test ray gives the stated repeated probabilities. -/
theorem hesse_repeated (B : Frame) (l : Label) :
    repeated (ensemble B) (hesse B l) 2 = 1 / 6 ∧
    repeated haar (hesse B l) 2 = 1 / 6 ∧
    repeated (ensemble B) (hesse B l) 3 = 1 / 8 ∧
    repeated haar (hesse B l) 3 = 1 / 10 := by
  norm_num [repeated_ensemble, repeated_haar]

/-- Example 34. The three tests at the rays of the orthonormal basis from which the
nine rays are built give an exclusion. -/
theorem hesse_basis (B : Frame) :
    chance (ensemble B) (basisRecord B) = 0 ∧ chance haar (basisRecord B) = 1 / 60 := by
  refine ⟨?_, basis_haar B⟩
  rw [chance, integral_ensemble]
  have h (l : Label) : ((basisRecord B).map (factor (hesse B l))).prod = 0 := by
    rcases l with ⟨j, p⟩
    change pop B (hesse B (j, p)) 0 * (pop B (hesse B (j, p)) 1 *
      (pop B (hesse B (j, p)) 2 * 1)) = 0
    fin_cases j <;> simp [hesse_midpoint]
  simp [h]

/-- Example 34, table. The first change and exclusion both have least length three. -/
theorem hesse_counts (B : Frame) :
    IsLeast {n | ∃ r : Record, r.length = n ∧ chance (ensemble B) r ≠ chance haar r} 3 ∧
    IsLeast {n | ∃ r : Record, r.length = n ∧ chance (ensemble B) r = 0 ∧
      0 < chance haar r} 3 := by
  obtain ⟨hE, hH⟩ := hesse_basis B
  have hlen : (basisRecord B).length = 3 := rfl
  have hdiff : chance (ensemble B) (basisRecord B) ≠ chance haar (basisRecord B) := by
    rw [hE, hH]
    norm_num
  have hpositive : 0 < chance haar (basisRecord B) := by
    rw [hH]
    norm_num
  constructor
  · refine ⟨⟨basisRecord B, hlen, hdiff⟩, ?_⟩
    rintro n ⟨r, hr, h⟩
    by_contra hn
    exact h (hesse_agree B r (by omega))
  · refine ⟨⟨basisRecord B, hlen, hE, hpositive⟩, ?_⟩
    rintro n ⟨r, hr, hz, hp⟩
    by_contra hn
    rw [← hesse_agree B r (by omega), hz] at hp
    exact (lt_irrefl 0) hp

end FairCoin.Qutrit
