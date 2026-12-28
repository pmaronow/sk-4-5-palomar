module
public import SX.Mid.Statements.Band
import UNativeLongKeep
import UNativeNearCut

namespace SKSharp.Mid.Proofs

open MeasureTheory Set SKUpper

private theorem keep_retained {D : Trial} {i : ℕ} {far : ℝ} {q : Level}
    (h : q ∈ SKSharp.UpperFlank.nativeLongKeep D i far) :
    q ∈ SKSharp.nativeNearRetained D i far ∧ q ∈ freeSupport D :=
  ⟨h.1.1, h.1.2⟩

private theorem retained_parts {D : Trial} {i : ℕ} {far : ℝ} {q : Level}
    (h : q ∈ SKSharp.nativeNearRetained D i far) :
    q ∈ hardNear D i far ∧ q ∈ physicalInterior ∧
      q ∉ SKSharp.nativeNearDeleted D i far :=
  ⟨h.1.1, h.1.2, h.2⟩

private theorem keep_subset_band (D : Trial) (i : ℕ) (far : ℝ) :
    SKSharp.UpperFlank.nativeLongKeep D i far ⊆ cdfBand D i := by
  intro q hq
  have hr := keep_retained hq
  have hp := retained_parts hr.1
  have hh : q ∈ cdfBand D i ∩ {q : Level | (varianceMap D q : ℝ) ≤ far * bandValue D.s i} :=
    hp.1
  exact hh.1

public theorem Restriction : SKSharp.MidRestrictionStatement := by
  intro D i far clock cut
  have hMeas : MeasurableSet (SKSharp.UpperFlank.nativeLongKeep D i far) :=
    (SKSharp.UpperFlank.nativeLongKeep_measurable clock cut.measurable).1
  refine ⟨hMeas, ae_restrict_mem hMeas, ?_, ?_, ?_⟩
  · exact Measure.restrict_mono (keep_subset_band D i far) le_rfl
  · intro q hq
    have hr := keep_retained hq
    have hp := retained_parts hr.1
    have hc := cut.retained q hr.1
    exact ⟨⟨⟨hp.1, hr.2⟩, hp.2.1⟩, hc.1, hc.2⟩
  · intro q hq hsel
    have hr := keep_retained hq
    have hp := retained_parts hr.1
    have hdel : q ∈ SKSharp.nativeNearDeleted D i far :=
      ⟨Set.mem_union_left _ hsel, hp.2.1⟩
    exact hp.2.2 hdel

end SKSharp.Mid.Proofs
