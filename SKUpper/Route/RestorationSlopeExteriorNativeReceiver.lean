module
public import SKUpper.Route.RestorationSlopeExteriorTerms
public import SKUpper.Route.TaylorProtectedExterior

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route.RestorationSlopeExterior

open Marked.NativeSchedule (AllGeometry SingleForkExterior singleForkFamily)
open ThermalPhaseSchedule (Exterior phaseFamily phaseAppends connected)

theorem measurable_nativeSingle (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (g : AllGeometry A) (t : ℝ) (full : Bool) :
    Measurable (fun x : SingleForkExterior =>
      packetValue D A (singleForkScheduledChoice A g x).val 0 1 none t full false) := by
  have h := measured dom g (F := singleForkFamily) 0 1 none (by intro q i j hn; cases hn) t full
  exact h.const_mul (sourcePrefactor D false)

theorem measurable_nativeProtectedPhase (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (g : AllGeometry A) (strict : Bool) (t : ℝ) (full : Bool) :
    Measurable (fun x : Exterior =>
      packetValue D A (connected (phaseAppends A g strict) x) 0 1 (some (x.val.2,2,3)) t full true) := by
  let clock := fun x : Exterior => x.val.2
  have hc : Measurable clock := measurable_subtype_coe.snd
  have h := measured dom g (F := phaseFamily strict) 0 1 (some (clock,2,3)) (by
    intro q i j he
    have eq : clock = q := congrArg Prod.fst (Option.some.inj he)
    simpa only [← eq] using hc) t full
  exact h.const_mul (sourcePrefactor D true)

theorem measurable_nativeProtected (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (g : AllGeometry A) (t : ℝ) (full : Bool) :
    Measurable (fun z : OrderedProtectedExterior D =>
      packetValue D A (scheduledProtectedEndpointPacket g z.property).val
        0 1 (some (z.val.2,2,3)) t full true) := by
  let x (z : OrderedProtectedExterior D) := protectedEndpointExterior z.val.1 z.val.2 z.property
  let f (strict : Bool) (a : Exterior) :=
    packetValue D A (connected (phaseAppends A g strict) a) 0 1 (some (a.val.2,2,3)) t full true
  have hx : Measurable x := measurable_protectedEndpointExterior D
  have he (z : OrderedProtectedExterior D) :
      packetValue D A (scheduledProtectedEndpointPacket g z.property).val
        0 1 (some (z.val.2,2,3)) t full true =
      if z.val.2 < z.val.1 then f true (x z) else f false (x z) := by
    have hp := scheduledProtectedEndpointPacket_eq_append g z.property
    have hq : (x z).val.2 = z.val.2 := protectedEndpointExterior_earlier z.property
    rw [hp]
    calc
      _ = f (decide (z.val.2 < z.val.1)) (x z) := by
        exact congrArg (fun q => packetValue D A
          (connected (phaseAppends A g (decide (z.val.2 < z.val.1))) (x z))
          0 1 (some (q,2,3)) t full true) hq.symm
      _ = _ := by split_ifs with h <;> simp [h]
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe.snd measurable_subtype_coe.fst)
    ((measurable_nativeProtectedPhase measured dom g true t full).comp hx)
    ((measurable_nativeProtectedPhase measured dom g false t full).comp hx)

end SKUpper.Route.RestorationSlopeExterior
