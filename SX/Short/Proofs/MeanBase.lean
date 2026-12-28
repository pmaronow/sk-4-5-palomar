module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

private theorem meanBase_measurable_cdfBand (D : Trial) (j : ℕ)
    (hc : Continuous fun q : Level => cdf D q) : MeasurableSet (cdfBand D j) := by
  dsimp only [cdfBand]
  simp only [Set.ofPred_and, Set.ofPred_or]
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc.measurable).inter
    ((measurableSet_lt hc.measurable measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hc.measurable measurable_const))))

public theorem MeanBase : SKSharp.Mean.BaseStatement := by
  intro s n x
  obtain ⟨_, hclock, hmass, hle₁, hle₂, hres, hae, _⟩ := x.geometry
  obtain ⟨_, _, _, ⟨e, he⟩, hφ, _⟩ := hclock
  have hvar : varianceMap x.D = e := funext fun q => (he q).symm
  have hvc : Continuous (varianceMap x.D) := by
    rw [hvar]
    exact e.continuous
  have hcc : Continuous fun q : Level => cdf x.D q := hmass.2.2.2.1
  have hsub : x.η₀ ≤ freeMeasure x.D := hres.trans Measure.restrict_le_self
  have hreal : x.η₀.real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass x.D hsub
  have hat : ∀ q : Level, x.η₀ {q} = 0 := by
    intro q
    have h := Measure.le_iff'.1 hsub {q}
    rw [SKSharp.Heat.Placement.trialFree_atomless x.D hφ hmass q] at h
    exact le_zero_iff.1 h
  have hS : MeasurableSet (hardNear x.D x.i s.K.far ∩ physicalInterior) := by
    have hq : Measurable fun q : Level => (q : ℝ) := continuous_subtype_val.measurable
    have hvR : Measurable fun q : Level => (varianceMap x.D q : ℝ) :=
      (continuous_subtype_val.comp hvc).measurable
    have hband : MeasurableSet (cdfBand x.D x.i) := meanBase_measurable_cdfBand x.D x.i hcc
    have hvset : MeasurableSet {q : Level | (varianceMap x.D q : ℝ) ≤ s.K.far * x.v} :=
      measurableSet_le hvR measurable_const
    have hpi : MeasurableSet physicalInterior :=
      (measurableSet_lt measurable_const hq).inter (measurableSet_lt hq measurable_const)
    exact ((hband.inter hvset)).inter hpi
  have hcarrier : ∀ᵐ p ∂x.η₀, p ∈ hardNear x.D x.i s.K.far ∩ physicalInterior := by
    have h1 := ae_mono hres
    exact h1 (ae_restrict_mem hS)
  have hsupp : ∀ᵐ p ∂x.η₀, p ∈ freeSupport x.D := ae_mono hsub Measure.support_mem_ae
  have hv0 : 0 ≤ x.v := by
    unfold ShortCase.v bandValue
    exact mul_nonneg (by positivity) (le_of_lt x.D.floorRange.1)
  unfold SKSharp.Mean.Base
  refine ⟨hreal, hat, ?_⟩
  filter_upwards [hcarrier, hsupp] with p h1 h2
  refine ⟨⟨h1.2, h2⟩, ?_⟩
  obtain ⟨hc, hvm⟩ := h1.1
  obtain ⟨_, hcv, hcases⟩ := hc
  have hcdf : cdf x.D p ≤ 2 * x.v := by
    rcases hcases with h | ⟨h2v, h⟩
    · exact h.le
    · rw [h]; exact h2v.le
  have hvm' : (varianceMap x.D p : ℝ) ≤ |s.K.far| * x.v :=
    hvm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hv0)
  have hexp : (2 + |s.K.far|) * x.v = 2 * x.v + |s.K.far| * x.v := by ring
  rw [hexp]
  linarith

end SKSharp.Short.Proofs
