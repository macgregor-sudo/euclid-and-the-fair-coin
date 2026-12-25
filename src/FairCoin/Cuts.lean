module

public import FairCoin.Radial

/-!
# Three populations and two cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace FairCoin.Qutrit

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Kronecker Matrix Matrix.Norms.Elementwise ComplexConjugate

/-- Proposition 32. Barycentric coordinates a and c identify this planar simplex. -/
def triangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Proposition 32. The middle population is determined by the other two. -/
def bary (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, 1 - p.1 - p.2, p.2]

/-- Proposition 32. Twice planar Lebesgue measure on the half-unit triangle. -/
def triangleLaw : Measure (Fin 3 → ℝ) :=
  ((2 : ℝ≥0∞) • volume.restrict triangle).map bary

/-- Proposition 32. Two independent uniform cuts, with the same cuts on every copy. -/
def cuts : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

/-- Proposition 32. The successive lengths between the endpoints and the sorted cuts. -/
def lengths (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![min p.1 p.2, max p.1 p.2 - min p.1 p.2, 1 - max p.1 p.2]

/-- Proposition 32. The barycentric point for A = (1/2, √3/2), B = (0,0), C = (1,0). -/
def plot (p : Fin 3 → ℝ) : ℝ × ℝ := (p 0 / 2 + p 2, p 0 * Real.sqrt 3 / 2)

/-- Coordinates of the vector in its chosen orthonormal basis. -/
private def amplitudes (B : Frame) : E ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  B.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ))

/-- The squared moduli of the three amplitude coordinates, before radial normalization. -/
private def masses (z : Fin 3 → ℂ) : Fin 3 → ℝ :=
  fun i => Complex.normSq (z i)

/-- Sum of the squared amplitudes, the squared radius before normalization. -/
private def total (u : Fin 3 → ℝ) : ℝ := ∑ i, u i

private theorem measurable_masses : Measurable masses :=
  Measurable.of_eval fun i => Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)

private theorem masses_nonneg (z : Fin 3 → ℂ) (i : Fin 3) : 0 ≤ masses z i :=
  Complex.normSq_nonneg _

private theorem total_masses (B : Frame) (v : E) :
    total (masses (amplitudes B v)) = ‖v‖ ^ 2 := by
  simp only [total, masses, ← Complex.sq_norm]
  change ∑ i : Fin 3, ‖B.repr v i‖ ^ 2 = ‖v‖ ^ 2
  rw [← EuclideanSpace.norm_sq_eq, B.repr.norm_map]

private theorem masses_eq_pop (B : Frame) (x : UnitVec) :
    masses (amplitudes B x.val) = pop B x := by
  funext i
  change Complex.normSq (B.repr x.val i) = ‖inner ℂ (B i) x.val‖ ^ 2
  rw [OrthonormalBasis.repr_apply_apply, Complex.sq_norm]

private theorem pop_nonneg (B : Frame) (x : UnitVec) (i : Fin 3) : 0 ≤ pop B x i :=
  sq_nonneg _

private theorem total_pop (B : Frame) (x : UnitVec) : total (pop B x) = 1 := by
  rw [← masses_eq_pop, total_masses, mem_sphere_zero_iff_norm.mp x.property, one_pow]

private theorem measurable_pop (B : Frame) : Measurable (pop B) := by
  rw [show pop B = fun x : UnitVec => masses (amplitudes B x.val) from
    funext fun x => (masses_eq_pop B x).symm]
  exact measurable_masses.comp
    ((amplitudes B).toLinearMap.continuous_of_finiteDimensional.measurable.comp measurable_subtype_coe)

private def octant : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ici (0 : ℝ)

/-- Squared moduli send product volume to constant density on the positive octant. -/
private theorem map_masses_volume :
    (volume : Measure (Fin 3 → ℂ)).map masses =
      (ENNReal.ofReal Real.pi) ^ 3 • (volume : Measure (Fin 3 → ℝ)).restrict octant := by
  let c : NNReal := Real.pi.toNNReal
  have hc : ENNReal.ofReal Real.pi = (c : ℝ≥0∞) := rfl
  have hFinite : ∀ _ : Fin 3, SigmaFinite ((volume : Measure ℂ).map Complex.normSq) := fun _ => by
    rw [map_normSq_volume, hc, Measure.coe_nnreal_smul]
    infer_instance
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℂ))).map
      (fun z i => Complex.normSq (z i)) = _
  rw [Measure.pi_map_pi (hμ := hFinite) (fun _ => Complex.continuous_normSq.measurable.aemeasurable)]
  simp_rw [map_normSq_volume, hc, Measure.coe_nnreal_smul]
  refine Measure.pi_eq (μ := fun _ : Fin 3 => c • (volume : Measure ℝ).restrict (Ici 0)) ?_
  intro s hs
  rw [smul_apply, octant, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  simp only [smul_eq_mul, Measure.coe_nnreal_smul_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The volume scale of an orthonormal coordinate chart cancels when sphere area is normalized. -/
private theorem map_amplitude_masses (B : Frame) :
    ∃ k : ℝ≥0∞, (volume : Measure E).map (masses ∘ amplitudes B) =
      k • (volume : Measure (Fin 3 → ℝ)).restrict octant := by
  let L := (amplitudes B).restrictScalars ℝ
  obtain ⟨k, _, hk⟩ :=
    L.toLinearMap.exists_map_addHaar_eq_smul_addHaar
      (volume : Measure E) (volume : Measure (Fin 3 → ℂ)) L.surjective
  have hL : Measurable (amplitudes B) :=
    (amplitudes B).toLinearMap.continuous_of_finiteDimensional.measurable
  use (k : ℝ≥0∞) * (ENNReal.ofReal Real.pi) ^ 3
  rw [← Measure.map_map measurable_masses hL]
  change ((volume : Measure E).map L.toLinearMap).map masses = _
  rw [hk, Measure.map_smul _ measurable_masses.aemeasurable, map_masses_volume, smul_smul]

private theorem masses_smul (B : Frame) (r : ℝ) (v : E) (i : Fin 3) :
    masses (amplitudes B (r • v)) i = r ^ 2 * masses (amplitudes B v) i := by
  have h : amplitudes B (r • v) = r • amplitudes B v :=
    ((amplitudes B).restrictScalars ℝ).map_smul r v
  rw [h]
  simp only [masses, Pi.smul_apply, ← Complex.sq_norm, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

/-- The three squared amplitudes in the punctured unit ball range over a truncated octant. -/
private def shell : Set (Fin 3 → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ total u ∈ Ioo (0 : ℝ) 1}

/-- A pair of thresholds on the normalized first and last populations cuts out a cone. -/
private def sector (s t : ℝ) : Set (Fin 3 → ℝ) :=
  shell ∩ {u | s * total u ≤ u 0 ∧ t * total u ≤ u 2}

private theorem measurable_sector (s t : ℝ) : MeasurableSet (sector s t) := by
  have htotal : Continuous total := by
    unfold total
    fun_prop
  apply MeasurableSet.inter
  · change MeasurableSet ({u : Fin 3 → ℝ | ∀ i, 0 ≤ u i} ∩ total ⁻¹' Ioo 0 1)
    apply MeasurableSet.inter
    · rw [show {u : Fin 3 → ℝ | ∀ i, 0 ≤ u i} = octant from by
          ext u
          simp only [octant, mem_ofPred_eq, mem_univ_pi, mem_Ici]]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ici
    · exact htotal.measurable measurableSet_Ioo
  · exact (measurableSet_le (measurable_const.mul htotal.measurable) (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_const.mul htotal.measurable) (measurable_pi_apply 2))

/-- The cone over a sphere patch is the pullback of its sector in squared amplitudes. -/
private theorem cone_eq_preimage (B : Frame) (s t : ℝ) :
    Ioo (0 : ℝ) 1 • ((↑) '' {x : UnitVec | s ≤ pop B x 0 ∧ t ≤ pop B x 2}) =
      (masses ∘ amplitudes B) ⁻¹' sector s t := by
  ext v
  constructor
  · intro hv
    rcases Set.mem_smul.mp hv with ⟨r, hr, z, ⟨x, hx, rfl⟩, rfl⟩
    have hsum : total (masses (amplitudes B (r • x.val))) = r ^ 2 := by
      rw [total_masses, norm_smul, mem_sphere_zero_iff_norm.mp x.property,
        mul_one, Real.norm_eq_abs, sq_abs]
    have hpop (i : Fin 3) : masses (amplitudes B (r • x.val)) i = r ^ 2 * pop B x i := by
      rw [masses_smul, masses_eq_pop]
    change s ≤ pop B x 0 ∧ t ≤ pop B x 2 at hx
    change ((∀ i, 0 ≤ masses (amplitudes B (r • x.val)) i) ∧
      total (masses (amplitudes B (r • x.val))) ∈ Ioo (0 : ℝ) 1) ∧ _
    rw [hsum]
    refine ⟨⟨masses_nonneg _, pow_pos hr.1 2, ?_⟩, ?_⟩
    · nlinarith [hr.2, mul_pos hr.1 (sub_pos.mpr hr.2)]
    · change s * total (masses (amplitudes B (r • x.val))) ≤ masses (amplitudes B (r • x.val)) 0 ∧
        t * total (masses (amplitudes B (r • x.val))) ≤ masses (amplitudes B (r • x.val)) 2
      rw [hsum, hpop, hpop]
      exact ⟨by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _),
        by rw [mul_comm t]; exact mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)⟩
  · rintro ⟨⟨_, hr⟩, hs, ht⟩
    change total (masses (amplitudes B v)) ∈ Ioo (0 : ℝ) 1 at hr
    change s * total (masses (amplitudes B v)) ≤ masses (amplitudes B v) 0 at hs
    change t * total (masses (amplitudes B v)) ≤ masses (amplitudes B v) 2 at ht
    rw [total_masses] at hr hs ht
    have hr0 : 0 < ‖v‖ := by
      by_contra! h
      have hv0 : ‖v‖ = 0 := le_antisymm h (norm_nonneg _)
      simpa [hv0] using hr.1
    have hr1 : ‖v‖ < 1 := by
      by_contra! h
      exact (not_lt_of_ge (by nlinarith : 1 ≤ ‖v‖ ^ 2)) hr.2
    let x : UnitVec := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne'])⟩
    have hvx : ‖v‖ • x.val = v := by
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hcoords (i : Fin 3) : masses (amplitudes B v) i = ‖v‖ ^ 2 * pop B x i := by
      conv_lhs => rw [← hvx]
      rw [masses_smul, masses_eq_pop]
    apply Set.mem_smul.mpr
    refine ⟨‖v‖, ⟨hr0, hr1⟩, x.val, ⟨x, ?_, rfl⟩, hvx⟩
    change s ≤ pop B x 0 ∧ t ≤ pop B x 2
    rw [hcoords, mul_comm s] at hs
    rw [hcoords, mul_comm t] at ht
    exact ⟨le_of_mul_le_mul_left hs (pow_pos hr0 _),
      le_of_mul_le_mul_left ht (pow_pos hr0 _)⟩

private def sectorShift (s t : ℝ) : Fin 3 → ℝ := ![s, 0, t]

/-- The linear map taking each section of the set `shell` to its upper corner at `(s,t)`.
The set consists of the nonnegative triples with sum strictly between 0 and 1. -/
private def sectorMap (s t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' !![1 - t, s, s; 0, 1 - s - t, 0; t, t, 1 - s]

private theorem sectorMap_apply (s t : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    sectorMap s t u i = (1 - s - t) * u i + sectorShift s t i * total u := by
  fin_cases i <;>
    simp [sectorMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, sectorShift,
      total, Fin.sum_univ_three] <;> ring

private theorem total_sectorMap (s t : ℝ) (u : Fin 3 → ℝ) :
    total (sectorMap s t u) = total u := by
  calc
    total (sectorMap s t u) = (1 - s - t) * u 0 + s * total u +
        (1 - s - t) * u 1 + ((1 - s - t) * u 2 + t * total u) := by
      simp [total, Fin.sum_univ_three, sectorMap_apply, sectorShift]
    _ = total u := by simp only [total, Fin.sum_univ_three]; ring

/-- The radial coordinate has eigenvalue one and the two section coordinates scale equally. -/
private theorem det_sectorMap (s t : ℝ) :
    LinearMap.det (sectorMap s t) = (1 - s - t) ^ 2 := by
  rw [sectorMap, LinearMap.det_toLin', Matrix.det_fin_three]
  simp
  ring

/-- Scaling two directions in the set `shell` leaves its radial coordinate fixed. -/
private theorem image_sectorMap (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ 1 - s - t) :
    sectorMap s t '' shell = sector s t := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, hr⟩ := (show u ∈ shell from hu)
    have hp (i : Fin 3) : 0 ≤ sectorShift s t i := by
      fin_cases i <;> simp [sectorShift, hs, ht]
    change ((∀ i, 0 ≤ sectorMap s t u i) ∧ total (sectorMap s t u) ∈ Ioo 0 1) ∧
      s * total (sectorMap s t u) ≤ sectorMap s t u 0 ∧
      t * total (sectorMap s t u) ≤ sectorMap s t u 2
    simp only [total_sectorMap, sectorMap_apply]
    refine ⟨⟨fun i => add_nonneg (mul_nonneg hd (hu i)) (mul_nonneg (hp i) hr.1.le), hr⟩, ?_, ?_⟩
    · simpa [sectorShift] using le_add_of_nonneg_left (a := s * total u) (mul_nonneg hd (hu 0))
    · simpa [sectorShift] using le_add_of_nonneg_left (a := t * total u) (mul_nonneg hd (hu 2))
  · rintro ⟨⟨hv, hr⟩, hvs, hvt⟩
    change s * total v ≤ v 0 at hvs
    change t * total v ≤ v 2 at hvt
    have hsum : v 0 + v 1 + v 2 = total v := (Fin.sum_univ_three v).symm
    have hn (i : Fin 3) : 0 ≤ v i - sectorShift s t i * total v := by
      fin_cases i <;> norm_num [sectorShift] <;> linarith [hv 1]
    rcases hd.eq_or_lt with hd | hd
    · let u : Fin 3 → ℝ := ![0, total v, 0]
      have hu : total u = total v := by simp [total, u, Fin.sum_univ_three]
      refine ⟨u, ⟨?_, hu.symm ▸ hr⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [u, hr.1.le]
      · ext i
        have hprod : (1 - s - t) * total v = 0 := by rw [← hd, zero_mul]
        have he0 : sectorShift s t 0 * total v = v 0 := by simp [sectorShift]; linarith [hv 1]
        have he1 : sectorShift s t 1 * total v = v 1 := by simp [sectorShift]; linarith [hv 1]
        have he2 : sectorShift s t 2 * total v = v 2 := by simp [sectorShift]; linarith [hv 1]
        rw [sectorMap_apply, hu, ← hd, zero_mul, zero_add]
        fin_cases i <;> assumption
    · let u (i : Fin 3) : ℝ := (v i - sectorShift s t i * total v) / (1 - s - t)
      have hu : total u = total v := by
        rw [show total u = u 0 + u 1 + u 2 from Fin.sum_univ_three u]
        change (v 0 - s * total v) / (1 - s - t) + (v 1 - 0 * total v) / (1 - s - t) +
          (v 2 - t * total v) / (1 - s - t) = total v
        field_simp [hd.ne']
        rw [← hsum]
        ring
      refine ⟨u, ⟨fun i => div_nonneg (hn i) hd.le, hu.symm ▸ hr⟩, ?_⟩
      ext i
      rw [sectorMap_apply, hu]
      dsimp only [u]
      field_simp [hd.ne']
      ring

private theorem volume_sector (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume : Measure (Fin 3 → ℝ)) (sector s t) =
      ENNReal.ofReal (max (1 - s - t) 0 ^ 2) * volume shell := by
  by_cases hd : 0 ≤ 1 - s - t
  · rw [max_eq_left hd, ← image_sectorMap s t hs ht hd, Measure.addHaar_image_linearMap,
      det_sectorMap, abs_of_nonneg (sq_nonneg _)]
  · have he : sector s t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨⟨hu, hr⟩, hs', ht'⟩
      change s * total u ≤ u 0 at hs'
      change t * total u ≤ u 2 at ht'
      have hsum : u 0 + u 1 + u 2 = total u := (Fin.sum_univ_three u).symm
      have hlt := mul_neg_of_neg_of_pos (lt_of_not_ge hd) hr.1
      nlinarith [hu 1]
    rw [he, measure_empty, max_eq_right (le_of_not_ge hd)]
    simp

private def populationPatch (B : Frame) (s t : ℝ) : Set UnitVec :=
  {x | s ≤ pop B x 0 ∧ t ≤ pop B x 2}

private theorem measurable_populationPatch (B : Frame) (s t : ℝ) :
    MeasurableSet (populationPatch B s t) :=
  ((measurable_pi_apply 0).comp (measurable_pop B) measurableSet_Ici).inter
    ((measurable_pi_apply 2).comp (measurable_pop B) measurableSet_Ici)

private theorem haar_sector (B : Frame) :
    ∃ k : ℝ≥0∞, ∀ s t : ℝ, haar (populationPatch B s t) = k * volume (sector s t) := by
  obtain ⟨c, hc⟩ := map_amplitude_masses B
  let σ := (volume : Measure E).toSphere
  refine ⟨(σ univ)⁻¹ * Module.finrank ℝ E * c, fun s t => ?_⟩
  have hF : Measurable (masses ∘ amplitudes B) :=
    measurable_masses.comp (amplitudes B).toLinearMap.continuous_of_finiteDimensional.measurable
  change ((σ univ)⁻¹ • σ) (populationPatch B s t) = _
  rw [smul_apply, smul_eq_mul,
    (volume : Measure E).toSphere_apply' (measurable_populationPatch B s t)]
  change _ * (_ * (volume : Measure E)
    (Ioo (0 : ℝ) 1 • ((↑) '' {x : UnitVec | s ≤ pop B x 0 ∧ t ≤ pop B x 2}))) = _
  rw [cone_eq_preimage, ← Measure.map_apply hF (measurable_sector s t), hc,
    smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_sector s t)]
  have hsub : sector s t ⊆ octant := by
    intro u hu
    exact Set.mem_univ_pi.mpr hu.1.1
  rw [Set.inter_eq_self_of_subset_left hsub]
  ac_rfl

/-- The first and last populations have the joint upper-rectangle probabilities. -/
private theorem haar_rectangle (B : Frame) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    haar (populationPatch B s t) = ENNReal.ofReal (max (1 - s - t) 0 ^ 2) := by
  obtain ⟨k, hk⟩ := haar_sector B
  have hpatch : populationPatch B 0 0 = univ :=
    eq_univ_of_forall fun x => ⟨pop_nonneg B x 0, pop_nonneg B x 2⟩
  have hn := hk 0 0
  rw [hpatch, measure_univ, volume_sector 0 0 le_rfl le_rfl] at hn
  norm_num at hn
  rw [hk, volume_sector s t hs ht, ← mul_assoc, mul_comm k, mul_assoc, ← hn, mul_one]

private theorem measurable_triangle : MeasurableSet triangle :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

/-- An axis-parallel section at the first coordinate `a` has length `1 - a`. -/
private theorem volume_triangle :
    (volume : Measure (ℝ × ℝ)) triangle = ENNReal.ofReal (1 / 2) := by
  have hslice :
      (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' triangle)) =
        (Icc 0 1).indicator (fun x : ℝ => ENNReal.ofReal (1 - x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' triangle = Icc 0 (1 - x) from by
          ext y
          change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ 0 ≤ y ∧ y ≤ 1 - x
          exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩,
            fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩,
        Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' triangle = ∅ from by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 at hy
          exact hx ⟨hy.1, by linarith [hy.2.1, hy.2.2]⟩,
        measure_empty]
  have hcont : Continuous (fun x : ℝ => 1 - x) := by fun_prop
  have hint : IntegrableOn (fun x : ℝ => 1 - x) (Icc 0 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnonneg : ∀ᵐ x : ℝ ∂volume.restrict (Icc 0 1), 0 ≤ 1 - x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using sub_nonneg.mpr hx.2
  rw [Measure.volume_eq_prod, Measure.prod_apply measurable_triangle, hslice,
    lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Trimming the sides leaves a translated homothetic copy of the coordinate triangle. -/
private theorem triangle_corner (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ 1 - s - t) :
    (Ici s ×ˢ Ici t) ∩ triangle = (s,t) +ᵥ ((1 - s - t) • triangle) := by
  ext p
  constructor
  · rintro ⟨hp, htri⟩
    obtain ⟨hps, hpt⟩ := (show s ≤ p.1 ∧ t ≤ p.2 from hp)
    have hsum : p.1 + p.2 ≤ 1 := htri.2.2
    rcases hd.eq_or_lt with hd | hd
    · have hp' : p = (s,t) := Prod.ext (by linarith) (by linarith)
      refine ⟨(0, 0), ?_, ?_⟩
      · refine ⟨(0, 0), ?_, ?_⟩
        · norm_num [triangle]
        · simp
      · simpa using hp'.symm
    · let q : ℝ × ℝ := ((p.1 - s) / (1 - s - t), (p.2 - t) / (1 - s - t))
      have hq : q ∈ triangle := by
        refine ⟨div_nonneg (sub_nonneg.mpr hps) hd.le,
          div_nonneg (sub_nonneg.mpr hpt) hd.le, ?_⟩
        change (p.1 - s) / (1 - s - t) + (p.2 - t) / (1 - s - t) ≤ 1
        rw [← add_div, div_le_one hd]
        linarith
      refine ⟨(1 - s - t) • q, ⟨q, hq, rfl⟩, ?_⟩
      apply Prod.ext
      · change s + (1 - s - t) * ((p.1 - s) / (1 - s - t)) = p.1
        field_simp [hd.ne']
        ring
      · change t + (1 - s - t) * ((p.2 - t) / (1 - s - t)) = p.2
        field_simp [hd.ne']
        ring
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨hq1, hq2, hqsum⟩ := (show 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 from hq)
    change (s ≤ s + (1 - s - t) * q.1 ∧ t ≤ t + (1 - s - t) * q.2) ∧
      (0 ≤ s + (1 - s - t) * q.1 ∧ 0 ≤ t + (1 - s - t) * q.2 ∧
        (s + (1 - s - t) * q.1) + (t + (1 - s - t) * q.2) ≤ 1)
    have h1 := mul_nonneg hd hq1
    have h2 := mul_nonneg hd hq2
    have h3 := mul_le_mul_of_nonneg_left hqsum hd
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by nlinarith⟩

/-- Area probability above two nonnegative thresholds in the coordinate triangle. -/
theorem triangle_rectangle (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((2 : ℝ≥0∞) • volume.restrict triangle) (Ici s ×ˢ Ici t) =
      ENNReal.ofReal (max (1 - s - t) 0 ^ 2) := by
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici)]
  by_cases hd : 0 ≤ 1 - s - t
  · have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    rw [max_eq_left hd, triangle_corner s t hs ht hd, measure_vadd,
      Measure.addHaar_smul_of_nonneg volume hd, hrank, volume_triangle]
    rw [mul_left_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · have he : (Ici s ×ˢ Ici t) ∩ triangle = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp, ht'⟩
      have hp' : s ≤ p.1 ∧ t ≤ p.2 := hp
      have ht'' : p.1 + p.2 ≤ 1 := ht'.2.2
      linarith [lt_of_not_ge hd, hp'.1, hp'.2]
    rw [he, measure_empty, max_eq_right (le_of_not_ge hd)]
    norm_num

/-- Upper rectangles determine a finite Borel measure in two real coordinates. -/
private theorem ext_upper_rectangles {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t : ℝ, μ (Ici s ×ˢ Ici t) = ν (Ici s ×ˢ Ici t)) : μ = ν := by
  have first (t : ℝ) :
      (μ.restrict (univ ×ˢ Ici t)).fst = (ν.restrict (univ ×ˢ Ici t)).fst := by
    apply Measure.ext_of_Ici
    intro s
    rw [Measure.fst_apply measurableSet_Ici, Measure.fst_apply measurableSet_Ici,
      Measure.restrict_apply (measurable_fst measurableSet_Ici),
      Measure.restrict_apply (measurable_fst measurableSet_Ici)]
    convert h s t using 2 <;> ext p <;> simp [Prod.le_def]
  apply Measure.ext_prod
  intro s t hs ht
  have second : (μ.restrict (s ×ˢ univ)).snd = (ν.restrict (s ×ˢ univ)).snd := by
    apply Measure.ext_of_Ici
    intro y
    have hy := congrArg (fun m : Measure ℝ => m s) (first y)
    rw [Measure.fst_apply hs, Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
      Measure.restrict_apply (measurable_fst hs)] at hy
    rw [Measure.snd_apply measurableSet_Ici, Measure.snd_apply measurableSet_Ici,
      Measure.restrict_apply (measurable_snd measurableSet_Ici),
      Measure.restrict_apply (measurable_snd measurableSet_Ici)]
    convert hy using 2 <;> ext p <;> simp [and_comm]
  have ht' := congrArg (fun m : Measure ℝ => m t) second
  rw [Measure.snd_apply ht, Measure.snd_apply ht,
    Measure.restrict_apply (measurable_snd ht), Measure.restrict_apply (measurable_snd ht)] at ht'
  convert ht' using 2 <;> ext p <;> simp [and_comm]

/-- The first and last populations recover the middle one by normalization. -/
private def endPop (B : Frame) (x : UnitVec) : ℝ × ℝ := (pop B x 0, pop B x 2)

private theorem measurable_endPop (B : Frame) : Measurable (endPop B) := by
  have h (i : Fin 3) : Measurable (fun x : UnitVec => pop B x i) :=
    (measurable_pi_apply i).comp (measurable_pop B)
  exact (h 0).prodMk (h 2)

private theorem measurable_bary : Measurable bary := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst
  · exact (measurable_const.sub measurable_fst).sub measurable_snd
  · exact measurable_snd

private theorem bary_endPop (B : Frame) (x : UnitVec) : bary (endPop B x) = pop B x := by
  funext i
  fin_cases i
  · rfl
  · have hsum := total_pop B x
    simp only [total, Fin.sum_univ_three] at hsum
    change 1 - pop B x 0 - pop B x 2 = pop B x 1
    linarith
  · rfl

/-- No nonnegative population is excluded by a nonpositive threshold. -/
private theorem clamp_populationPatch (B : Frame) (s t : ℝ) :
    populationPatch B s t = populationPatch B (max s 0) (max t 0) := by
  ext x
  change (s ≤ pop B x 0 ∧ t ≤ pop B x 2) ↔ (max s 0 ≤ pop B x 0 ∧ max t 0 ≤ pop B x 2)
  rw [max_le_iff, max_le_iff]
  simp [pop_nonneg]

private theorem clamp_triangle (s t : ℝ) :
    (Ici s ×ˢ Ici t) ∩ triangle = (Ici (max s 0) ×ˢ Ici (max t 0)) ∩ triangle := by
  ext p
  change ((s ≤ p.1 ∧ t ≤ p.2) ∧ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1)) ↔
    ((max s 0 ≤ p.1 ∧ max t 0 ≤ p.2) ∧ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1))
  simp only [max_le_iff]
  tauto

private theorem endPop_law (B : Frame) :
    haar.map (endPop B) = (2 : ℝ≥0∞) • volume.restrict triangle := by
  apply ext_upper_rectangles
  intro s t
  rw [Measure.map_apply (measurable_endPop B) (measurableSet_Ici.prod measurableSet_Ici)]
  change haar (populationPatch B s t) = _
  rw [clamp_populationPatch, haar_rectangle B _ _ (le_max_right _ _) (le_max_right _ _)]
  have hr :
      ((2 : ℝ≥0∞) • volume.restrict triangle) (Ici s ×ˢ Ici t) =
        ((2 : ℝ≥0∞) • volume.restrict triangle) (Ici (max s 0) ×ˢ Ici (max t 0)) := by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_Ici.prod measurableSet_Ici)]
    rw [clamp_triangle]
  rw [hr, triangle_rectangle _ _ (le_max_right _ _) (le_max_right _ _)]

/-- Proposition 32. The uniform distribution on the unit vectors of C^3 has total mass one. -/
theorem haar_probability : IsProbabilityMeasure haar := by
  infer_instance

/-- Proposition 32. The populations have the joint uniform area law in every basis. -/
theorem population_law (B : Frame) : haar.map (pop B) = triangleLaw := by
  rw [triangleLaw, ← endPop_law B, Measure.map_map measurable_bary (measurable_endPop B)]
  congr 1
  exact (funext (bary_endPop B)).symm

/-- Unsigned double area, computed by the determinant of the two sides. -/
def doubleArea (x y z : ℝ × ℝ) : ℝ :=
  |(y.1 - x.1) * (z.2 - x.2) - (z.1 - x.1) * (y.2 - x.2)|

end FairCoin.Qutrit
