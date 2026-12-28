module
public import SX.Long.Statements.TaylorBasic

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper
open scoped Classical ENNReal Topology
open UpperFlank

private theorem memBandP {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem bandBorelP (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  rw [show cdfBand D j =
    {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j} from
    Set.ext fun _ => memBandP]
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

private theorem bandMassP (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (bandBorelP D j), Measure.restrict_apply (hq (bandBorelP D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(memBandP.mp hb).2,D.floorRange.1,hc]⟩

private theorem base_of_row (d : SKSharp.Long.Row) : SKSharp.Long.Taylor.Base d := by
  have hρ : 0 < d.D.ρ := d.ht.1
  have hr : 0 < radius d.D.N := radius_pos d.D.positiveSize
  have hA : 1 ≤ d.A := (one_le_div (sq_pos_of_pos hr)).2 d.geo.time.1
  have hA₀ : 0 < d.A := zero_lt_one.trans_le hA
  obtain ⟨S, Qp, W, Cv, j, -, -, -, -, -, hηS, hS, -, hGeo⟩ := d.geo.generation
  have hNear : ∀ q ∈ S, SKSharp.Long.Taylor.Near d q := by
    intro q hq
    obtain ⟨⟨⟨hNH, hFS⟩, hPI⟩, hcurv, -⟩ := hS q hq
    unfold SKSharp.Long.Taylor.Near SKSharp.Long.Taylor.At
    refine ⟨⟨⟨?_, ?_⟩, hFS⟩, ⟨hNH, ?_⟩⟩
    · exact Subtype.coe_lt_coe.mp (by simpa using hPI.1)
    · exact Subtype.coe_lt_coe.mp (by simpa using hPI.2)
    · exact hcurv
  have hPair : ∀ᵐ z ∂d.π, SKSharp.Long.Taylor.Weak d z ∧ SKSharp.Long.Taylor.Weak d (SKSharp.Long.diag z) := by
    filter_upwards [hGeo.pair] with z hz
    have h1 := hNear _ hz.2.1
    have h2 := hNear _ hz.2.2.1
    unfold SKSharp.Long.Taylor.Weak
    exact ⟨⟨hz.1.le, h1, h2⟩, ⟨le_rfl, h2, h2⟩⟩
  have hsize : d.π.real univ ≤ 2 * d.v := by
    have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
    have h1 : d.π univ ≤ d.η univ := by
      have := hGeo.earlier univ
      rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at this
    have h2 : d.η univ ≤ freeMeasure d.D (cdfBand d.D d.i) := by
      have := d.geo.band univ
      rwa [Measure.restrict_apply_univ] at this
    calc d.π.real univ = (d.π univ).toReal := rfl
      _ ≤ (freeMeasure d.D (cdfBand d.D d.i)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans h2)
      _ = (freeMeasure d.D).real (cdfBand d.D d.i) := rfl
      _ ≤ 2 * bandValue d.D.s d.i := by
          have := bandMassP d.D d.i
          rw [measureReal_def, Measure.restrict_apply_univ] at this
          exact this
  have hVar : Integrable (SKSharp.Long.Taylor.variance d) d.η :=
    (physicalTraceDecompositionV3 d.D hρ).varianceIntegrable.mono_measure
      (d.geo.band.trans Measure.restrict_le_self)
  have hΔ : 0 ≤ d.Δ := (inv_nonneg.2 (Nat.cast_nonneg _)).trans d.moment.2.1
  have hH : 0 < d.H := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hB : 0 ≤ d.B := mul_nonneg hr.le (Real.rpow_nonneg hA₀.le _)
  have hM : 0 < d.M := SKSharp.Energy.clockMass_pos d.D hρ
  refine
    { signs := ⟨hM, Geometry.bandValue_pos d.D d.i, d.geo.scales.2.2, hH, hB, hΔ⟩
      noAtoms := fun x => actualFree_atomless d.geo.clock d.geo.mass x
      finite := hGeo.finite
      size := hsize
      earlier := hGeo.earlier
      later := hGeo.later
      near := by
        filter_upwards [hηS] with p hp
        exact hNear p hp
      pair := hPair
      varianceInt := hVar }

public theorem TaylorBase : SKSharp.Long.Taylor.BaseStatement := by
  intro d
  exact base_of_row d

end SKSharp.Long.Proofs
