module

public import FairCoin.Vertices
public import FairCoin.Area
public import FairCoin.Scores

/-!
# Height moments and the two least lengths
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin.Solid

/-- Proposition 29. The solid's mean for the first power of the height whose mean
differs from the sphere's. -/
def firstMoment : Solid → ℝ
  | tetra => 2/9
  | octa => 1/3
  | cube => 7/27
  | icosa => 13/75
  | dodeca => 37/243

/-- Proposition 29. The mean j-th power at a specified pole. -/
def power (μ : Law) (b : Point) (j : ℕ) := μ (fun x => height x b ^ j)

/-- The degree-zero comparison uses a probability measure. -/
theorem area_mass : area (fun _ => 1) = 1 := by
  have ht := area_yes_pow (normalize 0) 0
  simpa using ht

/-- A table row evaluates every height moment. -/
theorem vertex_power (s : Solid) (i : Fin s.count) (j : ℕ) :
    power (uniform s.vertex) (s.vertex i) j = s.row (fun x => x ^ j) / s.count := by
  rw [power, uniform_apply, Fintype.card_fin, height_sum s i (fun x => x ^ j)]

/-- The table also evaluates the probability of repeated yes. -/
theorem vertex_q (s : Solid) (i : Fin s.count) (j : ℕ) :
    q (uniform s.vertex) (s.vertex i) j = s.row (fun x => ((1+x)/2) ^ j) / s.count := by
  rw [q, uniform_apply, Fintype.card_fin]
  exact congrArg (fun a : ℝ => a / (s.count : ℝ)) (height_sum s i (fun x => ((1+x)/2) ^ j))

/-- Proposition 29. The moments through the first power whose mean differs, at every vertex. -/
theorem moments (s : Solid) (i : Fin s.count) :
    let b := vertex s i
    let μ := uniform (vertex s)
    (∀ j < s.depth, power μ b j = power area b j) ∧
      power μ b s.depth = s.firstMoment ∧ power area b s.depth < s.firstMoment ∧
      (s ≠ tetra → ∀ j, Odd j → power μ b j = 0) := by
  dsimp only
  simp only [vertex_power]
  simp only [power, area_height_pow]
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h4 : Real.sqrt 5 ^ 4 = 25 := by
    change Real.sqrt 5 ^ (2 * 2 : ℕ) = _
    rw [pow_mul, h5]
    norm_num
  have h6 : Real.sqrt 5 ^ 6 = 125 := by
    change Real.sqrt 5 ^ (2 * 3 : ℕ) = _
    rw [pow_mul, h5]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    cases s <;> norm_num [depth] at hj <;> interval_cases j <;>
      norm_num [row, count, Nat.even_iff, div_pow, h5, h4] <;> ring
  · cases s <;> norm_num [depth, firstMoment, count, row, div_pow, h5, h4, h6]
  · cases s <;> norm_num [depth, firstMoment, Nat.even_iff]
  · intro ht j hj
    have hn : j ≠ 0 := by rintro rfl; simp at hj
    cases s <;> first | contradiction | simp [row, neg_div, hj.neg_pow, hn]

/-- At the first power of the height whose mean differs, only the leading term survives
when the reading is raised to that power (Theorem 30). -/
theorem gap_of_lower (μ ν : Law) (b : Point) (k : ℕ)
    (h : ∀ j < k, power μ b j = power ν b j) :
    q μ b k - q ν b k = (power μ b k - power ν b k) / 2 ^ k := by
  have expansion (L : Law) :
      q L b k = (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * power L b j) / 2 ^ k := by
    have hf : (fun x => yes x b ^ k) =
        ((2 : ℝ) ^ k)⁻¹ • ∑ j ∈ Finset.range (k+1),
          (k.choose j : ℝ) • (fun x => height x b ^ j) := by
      funext x
      simp only [yes, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [div_pow, div_eq_inv_mul, add_comm, add_pow]
      simp [mul_comm]
    rw [q, hf, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul]
    simp only [map_smul, smul_eq_mul, power]
  rw [expansion, expansion, ← sub_div, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range k, (k.choose j : ℝ) * power μ b j) =
      ∑ j ∈ Finset.range k, (k.choose j : ℝ) * power ν b j :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  simp [hsum]

/-- Theorem 30. All smaller numbers of tests and the exact positive excess. -/
theorem at_vertex (s : Solid) (i : Fin s.count) :
    let b := vertex s i
    let μ := uniform (vertex s)
    (∀ k < s.depth, q μ b k = 1 / ((k : ℝ) + 1)) ∧
      q μ b s.depth - 1 / ((s.depth : ℝ) + 1) = s.excess ∧ 0 < s.excess := by
  dsimp only
  obtain ⟨hlo, hfirst, _⟩ := moments s i
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have he := gap_of_lower (uniform s.vertex) area (s.vertex i) k
      (fun j hj => hlo j (lt_trans hj hk))
    rw [hlo k hk, sub_self, zero_div, (area_repeat _ _).1] at he
    exact sub_eq_zero.mp he
  · have he := gap_of_lower (uniform s.vertex) area (s.vertex i) s.depth hlo
    rw [(area_repeat _ _).1, hfirst, power, area_height_pow] at he
    rw [he]
    cases s <;> norm_num [depth, firstMoment, excess, Nat.even_iff]
  · cases s <;> norm_num [excess]

/-- Every realization of the vertex Gram matrix gives the same two counts. -/
private theorem table_comparison (s : Solid) (v : Fin s.count → Point)
    (hv : ∀ i j, height (v i) (v j) = height (vertex s i) (vertex s j)) :
    First (uniform v) area s.depth ∧ Exclusion (uniform v) area s.count ∧
      ∀ i, q (uniform v) (v i) s.depth - q area (v i) s.depth = s.excess ∧
        q area (v i) s.depth < q (uniform v) (v i) s.depth := by
  have hn : 0 < s.count := by cases s <;> decide
  let z : Fin s.count := ⟨0, hn⟩
  have : Nonempty (Fin s.count) := ⟨z⟩
  have inj : Function.Injective v := by
    intro i j heq
    have hij := hv i j
    rw [heq, height_self] at hij
    apply s.vertex_injective
    have h0 : yes (s.vertex i) (antipode (s.vertex j)) = 0 := by
      rw [yes_antipode, yes, ← hij]
      norm_num
    simpa using (yes_eq_zero_iff _ _).mp h0
  have symm : Homogeneous v := by
    intro i j
    obtain ⟨σ, hs, h⟩ := s.homogeneous i j
    exact ⟨σ, hs, fun a b => by rw [hv, hv, h]⟩
  have transport (i : Fin s.count) (k : ℕ) :
      q (uniform v) (v i) k = q (uniform s.vertex) (s.vertex i) k := by
    simp only [q, uniform_apply, yes, hv]
  have crit (k : ℕ) := one_vertex v symm z area k area_mass (fun b => (area_repeat b k).1)
  have gain (i : Fin s.count) :
      q (uniform v) (v i) s.depth - q area (v i) s.depth = s.excess ∧
      q area (v i) s.depth < q (uniform v) (v i) s.depth := by
    rw [transport, (area_repeat _ _).1]
    exact ⟨(at_vertex s i).2.1, sub_pos.mp ((at_vertex s i).2.1.symm ▸
      (at_vertex s i).2.2)⟩
  refine ⟨⟨?_, ?_⟩, ?_, gain⟩
  · intro h
    have he := (crit s.depth).mp h
    exact (gain z).2.ne (by rw [he, (area_repeat _ _).1])
  · intro k hk
    by_contra! hlt
    exact hk ((crit k).mpr (by rw [transport]; exact (at_vertex s z).1 k hlt))
  · simpa only [Fintype.card_fin] using
      exclusion_uniform v inj area (prob_pos_of_nullSingleton surface)

/-- Theorem 30. The least length over arbitrary records and the exclusion count. -/
theorem comparison (s : Solid) :
    let μ := uniform (vertex s)
    First μ area s.depth ∧ Exclusion μ area s.count ∧
      ∀ i, q μ (vertex s i) s.depth - q area (vertex s i) s.depth = s.excess ∧
        q area (vertex s i) s.depth < q μ (vertex s i) s.depth :=
  table_comparison s s.vertex (fun _ _ => rfl)

/-- Theorem 30. The same comparison in every placement, including reflections.
The labels need only give the same Gram matrix as the coordinates. -/
theorem comparison_placed (s : Solid) (v : Fin s.count → Point)
    (hv : ∀ i j, height (v i) (v j) = height (vertex s i) (vertex s j)) :
    First (uniform v) area s.depth ∧ Exclusion (uniform v) area s.count ∧
      ∀ i, q (uniform v) (v i) s.depth - q area (v i) s.depth = s.excess ∧
        q area (v i) s.depth < q (uniform v) (v i) s.depth :=
  table_comparison s v hv

/-- Example 22. Four answers no at the four tetrahedral vertices. -/
def tetraNo : List Point := List.ofFn (fun i => antipode (vertex tetra i))

/-- Alternate cube vertices have zero sum of heights and a constant sum
of squared heights. This is the coordinate calculation in Example 22. -/
private theorem tetra_sums (x : Point) :
    (∑ i : Fin 4, height x (vertex tetra i)) = 0 ∧
    (∑ i : Fin 4, height x (vertex tetra i) ^ 2) = 4 / 3 := by
  have scale (i : Fin 4) :
      height x (vertex tetra i) =
        (Real.sqrt 12)⁻¹ * dot x.val (alternate i) := by
    have he : dot (alternate i : Vec) (alternate i) = 12 := by
      fin_cases i <;> norm_num [dot, alternate]
    change dot x.val (normalize (alternate i)).val = _
    rw [normalize_val (by rw [he]; norm_num), he]
    simp only [dot, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Fin.sum_univ_four, scale]
  constructor
  · norm_num [dot, alternate]
    ring
  · calc
      _ = (Real.sqrt 12)⁻¹ ^ 2 * 16 * dot x.val x.val := by
        generalize (Real.sqrt 12)⁻¹ = r
        norm_num [alternate, dot]
        ring
      _ = _ := by rw [x.property, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The symmetric quartic reduces to a sum of the third and fourth powers. -/
private theorem quartic (a b c d : ℝ) (h : a + b + c + d = 0)
    (hs : a^2 + b^2 + c^2 + d^2 = 4/3) :
    (1-(1+a)/2) * (1-(1+b)/2) * (1-(1+c)/2) * (1-(1+d)/2) =
      (5/9 - (a^3 + b^3 + c^3 + d^3)/3 - (a^4 + b^4 + c^4 + d^4)/4)/16 := by
  have hd : d = -(a+b+c) := by linarith
  subst d
  linear_combination ((a^2+b^2+c^2+(-(a+b+c))^2 - 8/3) / 128) * hs

/-- Example 22. The pointwise product for all four answers no. -/
theorem tetra_product (x : Point) :
    (tetraNo.map (yes x)).prod =
      (5/9 - (∑ i, height x (vertex tetra i) ^ 3) / 3 -
        (∑ i, height x (vertex tetra i) ^ 4) / 4) / 16 := by
  obtain ⟨hs, hq⟩ := tetra_sums x
  rw [Fin.sum_univ_four] at hs hq
  rw [tetraNo, List.map_ofFn, List.prod_ofFn]
  change (∏ i : Fin 4, yes x (antipode (vertex tetra i))) =
    (5/9 - (∑ i : Fin 4, height x (vertex tetra i) ^ 3) / 3 -
     (∑ i : Fin 4, height x (vertex tetra i) ^ 4) / 4) / 16
  simp only [yes_antipode, Fin.prod_univ_four, Fin.sum_univ_four]
  exact quartic _ _ _ _ hs hq

/-- Example 22. The agreement, the three repeated tests, and the four answers no. -/
theorem tetra_example :
    let μ := uniform (vertex tetra)
    (∀ k ≤ 2, Agree μ area k) ∧
      (∀ i, q μ (vertex tetra i) 3 = 5/18 ∧ q area (vertex tetra i) 3 = 1/4) ∧
      prob μ tetraNo = 0 ∧ prob area tetraNo = 1/45 := by
  let v : Fin 4 → Point := vertex tetra
  have eq (j : ℕ) :
      area (fun x => ∑ i : Fin 4, height x (v i) ^ j) =
      4 * (if Even j then 1 / ((j : ℝ) + 1) else 0) := by
    have hfun : (fun x => ∑ i : Fin 4, height x (v i) ^ j) =
        ∑ i : Fin 4, (fun x => height x (v i) ^ j) := by
      ext x
      rw [Finset.sum_apply]
    rw [hfun, map_sum]
    simp [area_height_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    by_contra he
    exact (by decide : ¬ tetra.depth ≤ 2) (le_trans ((comparison tetra).1.2 he) hk)
  · intro i
    obtain ⟨-, hg, -⟩ := at_vertex tetra i
    norm_num [depth, excess] at hg
    exact ⟨by linarith, by norm_num [(area_repeat _ _).1]⟩
  · change prob (weighted v (fun _ => (Fintype.card (Fin 4) : ℝ)⁻¹)) tetraNo = 0
    exact all_no_weighted (ι := Fin 4) v (fun _ => (Fintype.card (Fin 4) : ℝ)⁻¹) (Equiv.refl _)
  · have ht : (fun x => (tetraNo.map (yes x)).prod) =
        (16 : ℝ)⁻¹ • ((5/9 : ℝ) • (fun _ => (1 : ℝ)) -
          (3 : ℝ)⁻¹ • (fun x => ∑ i : Fin 4, height x (v i) ^ 3) -
          (4 : ℝ)⁻¹ • (fun x => ∑ i : Fin 4, height x (v i) ^ 4)) := by
      funext x
      rw [tetra_product]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, v]
      ring!
    rw [prob, ht]
    simp only [map_smul, map_sub, eq, area_mass, smul_eq_mul]
    norm_num [Nat.even_iff]

/-- Corollary 31. The two solid clauses, for conjunction with the hexagon clause. -/
theorem six_copies :
    First (uniform (vertex icosa)) area 6 ∧ Exclusion (uniform (vertex icosa)) area 12 ∧
    First (uniform (vertex dodeca)) area 6 ∧ Exclusion (uniform (vertex dodeca)) area 20 := by
  exact ⟨(comparison icosa).1, (comparison icosa).2.1, (comparison dodeca).1,
    (comparison dodeca).2.1⟩

end FairCoin.Solid
