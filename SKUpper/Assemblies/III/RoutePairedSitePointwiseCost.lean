module
public import SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
public import SKUpper.Statements.VI.ReservedClassChoiceSpanV6
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open private PairedSiteWithinMoveAEV6.mono supported_mean terminal_not_supported
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6

private theorem reservedWithinMove_of_site {D : Trial} {k : ℕ} {H : HistoryTree k}
    {P : WithinMove H.vertices k → Prop} (h : PairedSiteWithinMoveAEV6 D H P) :
    ReservedWithinMoveAEV6 D H P :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.mono fun _ hP _ => hP,h.2.2.2.2⟩

theorem protectedSitePointwiseCost
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {p q : Level} (originals : orderedOriginals D p q)
    (packet : protectedAppendsChoice D p q) :
    let A := packet.val
    ReservedWithinMoveAEV6 D A.base (fun u =>
      ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        |pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 q A u v| ≤ 288 / (D.N : ℝ))) := by
  intro A
  have h := protectedSite_supportedMeets originals packet
  have hterminal := terminal_not_supported contact slope domain
  have sr := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain.2.2
  apply reservedWithinMove_of_site
  refine h.mono fun u hu => ?_
  apply reservedWithinMove_of_site
  refine hu.mono fun v ⟨hfirst,hsecond⟩ => ?_
  let X := A.summand u v
  let G := X.history.original
  have hR : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 1)) G.level G.tree) :=
    (Marked.rawNormalizationV4 D K tag domain.2.1 domain.2.2 (sourceFace 0 1)).2
      _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hne : X.original 2 ≠ X.original 3 := ConnectedAppends.pair_neV6 A u v 0
  have hMean := protectedPacketRestMoment_siteCostV5 domain X q hR hne
    (protectedAppend_protectedMeetV6 packet u v)
    (supported_mean D _ hfirst hterminal) (supported_mean D _ hsecond hterminal)
  simp only [pairedRestPayoffV6,pairedPhysicalPayoffV6,← mul_sub,abs_mul]
  calc
    _ ≤ 6 * (48 / (D.N : ℝ)) := mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six sr X) hMean
      (abs_nonneg _) (by norm_num)
    _ = _ := by ring

end SKUpper.Route
