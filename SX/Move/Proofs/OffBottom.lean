module
public import SX.Move.Statements.Strict

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Scalar

public theorem OffBottom : SKSharp.MoveOffBottomStatement := by
  intro D n hn hN ht hc mass P _ G a b hab hG S t p hp hS hReady i Q
  have hp1 : varianceMap D t < 1 := hp
  obtain ⟨_, hφm, _, hφ1⟩ := CompactRow.trialVarianceClock_properties D hc
  have hφc : Continuous (varianceMap D) := (CompactRow.trialVarianceClock_properties D hc).1
  have hν : ∀ z : ClockLevel, parisiFreeMeasure (imageProfile D) D.s {z} = 0 := by
    intro z
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 z

  have hg := scalarLinearOff_tendsto_right D hc ht.1 G a b hab hG i (imageProfile D) mass.2.1 hν S
    (varianceMap D t) 1 hp1 hS hReady

  have hφtendsto : Tendsto (fun v => ((varianceMap D v : ClockLevel) : ℝ)) (𝓝[>] t)
      (𝓝[>] ((varianceMap D t : ClockLevel) : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact ((continuous_subtype_val.comp hφc).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      show ((varianceMap D t : ClockLevel) : ℝ) < ((varianceMap D v : ClockLevel) : ℝ)
      exact Subtype.coe_lt_coe.mpr (hφm (show t < v from hv))
  have ht1 : t < 1 := by
    by_contra h
    have h' := hφm.monotone (not_lt.mp h)
    rw [hφ1] at h'
    exact absurd hp1 (not_lt.mpr h')
  have hlt1 : ∀ᶠ v in 𝓝[>] t, v < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ht1)

  have hEq : ∀ᶠ v in 𝓝[>] t,
      linearResponseOff D ht.1 Q G a b (physicalPairChart D hc S a b (varianceMap D v)) i v =
        scalarLinearOff D hc ht.1 G a b i (imageProfile D) (S.pairChart (.inl a) (.inl b)
          (kernelLevel ((varianceMap D v : ClockLevel) : ℝ))) ((varianceMap D v : ClockLevel) : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hlt1] with v hv hv1
    have hpv : varianceMap D t < varianceMap D v := hφm (show t < v from hv)
    have hpv1 : varianceMap D v < 1 := by
      have h' := hφm hv1
      rwa [hφ1] at h'
    obtain ⟨w, hw1, hw2⟩ := exists_between hpv1
    have hSub : Icc (varianceMap D v) w ⊆ Ioo (varianceMap D t) 1 :=
      fun x hx => ⟨hpv.trans_le hx.1, hx.2.trans_lt hw2⟩
    have hT := hReady (varianceMap D v) ⟨hpv, hpv1⟩
    have geo : LinearSpineGeometry S a b (varianceMap D v) w :=
      ⟨bot_le.trans_lt hpv, hw1, hw2, S.avoidsWindow_mono hSub hS, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩
    have h := linearResponseOff_chart D hn hN ht hc mass G hab i geo (le_refl (varianceMap D v))
    have hψ : (trialClockEquiv D hc).symm (varianceMap D v) = v := by
      rw [← trialClockEquiv_eq D hc]
      exact (trialClockEquiv D hc).symm_apply_apply v
    rw [hψ] at h
    rw [kernelLevel_coe]
    exact h
  refine Filter.Tendsto.congr' (hEq.mono fun v hv => hv.symm) ?_
  exact hg.comp hφtendsto

end SKSharp.Move.Proofs
