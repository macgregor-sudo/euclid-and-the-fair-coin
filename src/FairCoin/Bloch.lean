module

public import FairCoin.Chords

/-!
# Qubit mixtures and test chances on the sphere
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Matrix

namespace FairCoin.Qubit

/-- The pure qubit projector in Section 1. The coordinates are those of Masanes and Müller,
*New Journal of Physics* 13 (2011), 063001, equations (15) and (38)–(39),
doi:10.1088/1367-2630/13/6/063001. -/
def proj (x : Point) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![(1 + (x.val 2 : ℂ)), (x.val 0 : ℂ) - Complex.I * (x.val 1 : ℂ);
    (x.val 0 : ℂ) + Complex.I * (x.val 1 : ℂ), (1 - (x.val 2 : ℂ))]

/-- Each unit Bloch vector gives a Hermitian idempotent of trace one. -/
theorem projector (x : Point) :
    (proj x).IsHermitian ∧ proj x * proj x = proj x ∧ Matrix.trace (proj x) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [proj, Matrix.conjTranspose_apply, sub_eq_add_neg]
  · have hx := x.property
    unfold dot at hx
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [proj, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
      nlinarith only [hx]
  · rw [proj, Matrix.trace_smul, Matrix.trace_fin_two_of]
    change (1 / 2 : ℂ) * ((1 + (x.val 2 : ℂ)) + (1 - (x.val 2 : ℂ))) = 1
    ring

/-- The opposite point represents the complementary test projector. -/
theorem antipode_complement (x : Point) : proj (antipode x) = 1 - proj x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [proj, antipode, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- Postulate 4. The two equally weighted mixtures coincide exactly when the
two chords have the same midpoint. -/
theorem equal_mixtures (x y c d : Point) :
    (1 / 2 : ℂ) • (proj x + proj y) = (1 / 2 : ℂ) • (proj c + proj d) ↔
      x.val + y.val = c.val + d.val := by
  constructor
  · intro h
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 0 1).re) h
    have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 1 0).im) h
    have h2 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 0 0).re) h
    norm_num [proj, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h0 h1 h2
    funext k
    fin_cases k
    · change x.val 0 + y.val 0 = c.val 0 + d.val 0
      linarith only [h0]
    · change x.val 1 + y.val 1 = c.val 1 + d.val 1
      linarith only [h1]
    · change x.val 2 + y.val 2 = c.val 2 + d.val 2
      linarith only [h2]
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    have h2 := congrFun h (2 : Fin 3)
    simp only [Pi.add_apply] at h0 h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [proj, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im] <;> linarith only [h0, h1, h2]

/-- Theorem 6. The two quantum trace probabilities agree with the diameter
reading and its complement. -/
theorem trace_chance (x b : Point) :
    Matrix.trace (proj x * proj b) = (yes x b : ℂ) ∧
      Matrix.trace (proj x * (1 - proj b)) = ((1 - yes x b : ℝ) : ℂ) := by
  have hy : Matrix.trace (proj x * proj b) = (yes x b : ℂ) := by
    rw [Matrix.trace_fin_two]
    apply Complex.ext <;>
      norm_num [proj, Matrix.mul_apply, Fin.sum_univ_two, yes, height, dot,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im] <;> ring
  refine ⟨hy, ?_⟩
  rw [mul_sub, mul_one, Matrix.trace_sub, (projector x).2.2, hy,
    Complex.ofReal_sub, Complex.ofReal_one]

end FairCoin.Qubit
