module
public import SKUpper.Route.RestorationSlopeExteriorNativeReceiver
public import SKUpper.Route.RestorationSlopeExteriorPadding
public import SKUpper.Assemblies.III.TaylorThirdOccurrenceV2
import SKUpper.MarkedAdapters.ActualMarkedHeatV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.Route.TaylorProtectedExterior
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route.RestorationSlopeExterior

open Marked.NativeSchedule (AllGeometry SingleForkExterior history_arity_pos)
open private forkBase_relabel from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private measurableSet_orderedProtected from SKUpper.Route.TaylorProtectedExterior

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem availableSource {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) : Nonempty (realizedChoices D) := by
  obtain ⟨A,a,_⟩ := Marked.realizedRankFamilyV4 D K tag dom
  exact ⟨⟨A,a⟩⟩

theorem singleSlope_measurable (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (t : ℝ) (full : Bool) :
    Measurable (fun p : SingleForkExterior => quadraticRestorationSlope D .oneOriginal p.val p.val t full) := by
  have available := availableSource dom
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  convert measurable_nativeSingle measured dom g t full using 1
  funext p
  let packet := singleForkScheduledChoice A.val g p
  have selected : Nonempty (singleForkAppendsChoice D p.val) := ⟨packet⟩
  obtain ⟨R,names,_⟩ := forkBase_relabel Marked.compensatedSourcePrunedRecordV3.2.1
    p.property.1 p.property.2 (Classical.choice selected) packet
  simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
  exact packetValue_eq_of_relabel dom g (Classical.choice selected).val packet.val 0 1 none t full false R names

theorem protectedSlope_measurable (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (t : ℝ) (full : Bool) :
    Measurable (fun z : OrderedProtectedExterior D =>
      quadraticRestorationSlope D .protectedPair z.val.1 z.val.2 t full) := by
  have available := availableSource dom
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  convert measurable_nativeProtected measured dom g t full using 1
  funext z
  let packet := scheduledProtectedEndpointPacket g z.property
  have selected : Nonempty (protectedAppendsChoice D z.val.1 z.val.2) := ⟨packet⟩
  simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
  exact protectedValue_agrees dom A.property g z.property (Classical.choice selected) packet t full

theorem slope_on_taylorDomain (measured : NativeIntegralMeasurableStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {mark : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (priced : TaylorPriceDomain D mark j d π) (t : ℝ) (full : Bool) :
    AEStronglyMeasurable (fun z => quadraticRestorationSlope D mark z.1 z.2 t full) π := by
  cases mark with
  | oneOriginal =>
    have emb := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : Level)) (b := 1))
    obtain ⟨f,hf,he⟩ := emb.exists_measurable_extend (singleSlope_measurable measured dom t full)
      (fun _ => ⟨(0 : ℝ)⟩)
    refine (hf.comp measurable_fst).aestronglyMeasurable.congr (priced.2.1.mono ?_)
    intro z hz
    rcases (show prescribedOriginal D z.1 ∧ z.1 = z.2 from hz) with ⟨h,diag⟩
    exact (congrFun he ⟨z.1,h.1.1,h.1.2⟩).trans
      (congrArg (fun v => quadraticRestorationSlope D .oneOriginal z.1 v t full) diag)
  | protectedPair =>
    obtain ⟨f,hf,he⟩ := (MeasurableEmbedding.subtype_coe (measurableSet_orderedProtected D)).exists_measurable_extend
      (protectedSlope_measurable measured dom t full) (fun _ => ⟨(0 : ℝ)⟩)
    exact hf.aestronglyMeasurable.congr (priced.2.1.mono fun z hz => congrFun he ⟨z,hz⟩)

def RestorationEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (mark : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level)),
      TaylorPriceDomain D mark j d π → ∀ full,
        AEStronglyMeasurable (fun z => quadraticRestorationSlope D mark z.1 z.2 1 full) π

theorem restorationEndpoint_of_native (measured : NativeIntegralMeasurableStatement) :
    RestorationEndpointStatement :=
  fun _ _ _ dom _ _ _ _ priced full => slope_on_taylorDomain measured dom priced 1 full

end SKUpper.Route.RestorationSlopeExterior
