module

public import SKUpper.Definitions.Geometry
public import SKUpper.Statements.II.PortablePremises
public import SKUpper.Statements.II.MomentWindowGoals

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper.W.K_II_6_ranks_57104d6a85be

private theorem restrictedQuantile_monotoneOn (η : Measure SKUpper.Level) :
    MonotoneOn (SKUpper.restrictedQuantile η) (Iic (η.real univ)) := by
  intro u hu v hv huv
  unfold SKUpper.restrictedQuantile
  apply monotone_projIcc
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro x ⟨hx, _⟩
    exact hx.1
  · refine ⟨1, ?_⟩
    constructor
    · constructor <;> norm_num
    · have hset : {q : SKUpper.Level | (q : ℝ) ≤ (1 : ℝ)} = (univ : Set SKUpper.Level) := by
        ext q
        simp [q.property.2]
      rw [hset]
      exact hv
  · intro x hx
    exact ⟨hx.1, huv.trans hx.2⟩

private theorem cdfBand_measurableSet (D : SKUpper.Trial) (j : ℕ) :
    MeasurableSet (SKUpper.cdfBand D j) := by
  have hcdf : Measurable (fun q : SKUpper.Level => SKUpper.cdf D q) := by
    change Measurable (fun q : SKUpper.Level => Paper.parisiCDF D.profile.val (q : ℝ))
    exact (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hfirst : MeasurableSet {q : SKUpper.Level | SKUpper.bandValue D.s j ≤ 1} := by
    by_cases h : SKUpper.bandValue D.s j ≤ 1 <;> simp [h]
  have hsecond : MeasurableSet {q : SKUpper.Level |
      SKUpper.bandValue D.s j ≤ SKUpper.cdf D q} :=
    measurableSet_le measurable_const hcdf
  have hthird : MeasurableSet {q : SKUpper.Level |
      SKUpper.cdf D q < 2 * SKUpper.bandValue D.s j} :=
    measurableSet_lt hcdf measurable_const
  have hconst : MeasurableSet {q : SKUpper.Level |
      (1 : ℝ) < 2 * SKUpper.bandValue D.s j} := by
    by_cases h : (1 : ℝ) < 2 * SKUpper.bandValue D.s j <;> simp [h]
  have heq : MeasurableSet {q : SKUpper.Level | SKUpper.cdf D q = 1} :=
    measurableSet_eq_fun hcdf measurable_const
  change MeasurableSet {q : SKUpper.Level |
    SKUpper.bandValue D.s j ≤ 1 ∧
      SKUpper.bandValue D.s j ≤ SKUpper.cdf D q ∧
        (SKUpper.cdf D q < 2 * SKUpper.bandValue D.s j ∨
          (1 < 2 * SKUpper.bandValue D.s j ∧ SKUpper.cdf D q = 1))}
  exact hfirst.inter (hsecond.inter (hthird.union (hconst.inter heq)))

theorem main :
    SKUpper.RestrictedRankStatement →
      SKUpper.PortableIIRankWindowLawStatement →
        SKUpper.PortableIIOrderedRankWindowSupportStatement →
          SKUpper.RestrictedWindowRanksOfDepsStatement := by
  intro _hRestrictedRank hRankWindow _hOrderedSupport hRestrictedRankAgain D j η hηband a b ha hab hb
  let π := SKUpper.windowLaw η a b
  have : IsFiniteMeasure (SKUpper.freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  have hηtop : η univ < ⊤ := by
    have hηle : η univ ≤ (SKUpper.freeMeasure D) univ := by
      calc
        η univ ≤ ((SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D j)) univ := Measure.le_iff'.1 hηband univ
        _ = (SKUpper.freeMeasure D) (SKUpper.cdfBand D j) := Measure.restrict_apply_univ _
        _ ≤ (SKUpper.freeMeasure D) univ := measure_mono (subset_univ _)
    exact lt_of_le_of_lt hηle (measure_lt_top _ _)
  have hηpos : 0 < η.real univ :=
    lt_of_lt_of_le (lt_of_le_of_lt ha hab) hb
  rcases hRestrictedRankAgain η hηtop hηpos with ⟨hQmeas, _hfull, hwindowProbability⟩
  have hprob : IsProbabilityMeasure π := hwindowProbability a b ha hab hb
  have hportable : SKPortable.RankWindowLawStatement := hRankWindow
  have hwindowLaw := hportable η hηtop a b ha hab.le hb
  have hpiEta : π ≤ (ENNReal.ofReal (b - a))⁻¹ • η := by
    exact (hwindowLaw.2.2 hab).2.1
  have hpiEtaBand : π ≤ (ENNReal.ofReal (b - a))⁻¹ •
      (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D j) := by
    calc
      π ≤ (ENNReal.ofReal (b - a))⁻¹ • η := hpiEta
      _ ≤ (ENNReal.ofReal (b - a))⁻¹ •
          (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D j) :=
        smul_mono_right _ hηband
  have hpiFree : π ≤ (ENNReal.ofReal (b - a))⁻¹ • SKUpper.freeMeasure D := by
    exact hpiEtaBand.trans (smul_mono_right _ Measure.restrict_le_self)
  have hdom : π ≤ ENNReal.ofReal (1 / (b - a)) • SKUpper.freeMeasure D := by
    simpa [one_div, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab)] using hpiFree
  have hbandEta : ∀ᵐ w ∂η, w ∈ SKUpper.cdfBand D j := by
    exact ae_mono hηband (ae_restrict_mem (cdfBand_measurableSet D j))
  have hbandPi : ∀ᵐ w ∂π, w ∈ SKUpper.cdfBand D j := by
    apply ae_mono hpiEta
    exact Measure.ae_smul_measure hbandEta ((ENNReal.ofReal (b - a))⁻¹)
  have hcdfLower : ∀ᵐ w : SKUpper.Level ∂π, SKUpper.bandValue D.s j ≤ SKUpper.cdf D w := by
    filter_upwards [hbandPi] with w hw
    unfold SKUpper.cdfBand at hw
    exact hw.2.1
  have hmapBase : ∀ᵐ q ∂((volume.restrict (Ioo a b)).map (SKUpper.restrictedQuantile η)),
      q ∈ closure (SKUpper.restrictedQuantile η '' Ioo a b) := by
    apply (ae_map_iff hQmeas.aemeasurable isClosed_closure.measurableSet).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact subset_closure ⟨w, hw, rfl⟩
  have hmap : ∀ᵐ q ∂π, q ∈ closure (SKUpper.restrictedQuantile η '' Ioo a b) := by
    change ∀ᵐ q ∂((ENNReal.ofReal (b - a))⁻¹ •
      ((volume.restrict (Ioo a b)).map (SKUpper.restrictedQuantile η))), _
    exact Measure.ae_smul_measure hmapBase ((ENNReal.ofReal (b - a))⁻¹)
  have hsupport : π.support ⊆ closure (SKUpper.restrictedQuantile η '' Ioo a b) :=
    Measure.support_subset_of_isClosed isClosed_closure hmap
  have hmono := restrictedQuantile_monotoneOn η
  refine ⟨hprob, hdom, hcdfLower, ?_⟩
  intro u hu hutu
  constructor
  · intro hua w hw
    have hwcl : w ∈ closure (SKUpper.restrictedQuantile η '' Ioo a b) := hsupport hw
    have hsubset : SKUpper.restrictedQuantile η '' Ioo a b ⊆
        Ici (SKUpper.restrictedQuantile η u) := by
      rintro q ⟨s, hs, rfl⟩
      apply hmono
      · exact hutu.le
      · exact (hs.2.trans_le hb).le
      · exact (lt_of_le_of_lt hua hs.1).le
    exact (closure_minimal hsubset isClosed_Ici) hwcl
  · intro hub w hw
    have hwcl : w ∈ closure (SKUpper.restrictedQuantile η '' Ioo a b) := hsupport hw
    have hsubset : SKUpper.restrictedQuantile η '' Ioo a b ⊆
        Iic (SKUpper.restrictedQuantile η u) := by
      rintro q ⟨s, hs, rfl⟩
      apply hmono
      · exact (hs.2.trans_le hb).le
      · exact hutu.le
      · exact (hs.2.trans_le hub).le
    exact (closure_minimal hsubset isClosed_Iic) hwcl

end SKUpper.W.K_II_6_ranks_57104d6a85be
