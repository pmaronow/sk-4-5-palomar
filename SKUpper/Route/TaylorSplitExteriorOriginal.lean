module
public import SKUpper.Route.TaylorSplitExteriorNative
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.Route.TaylorProtectedExterior
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.TaylorSplitExterior
open Marked.NativeSchedule
open ThermalPhaseSchedule (Exterior phaseFamily phaseAppends connected)
open private forkBase_relabel from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private measurableSet_orderedProtected from SKUpper.Route.TaylorProtectedExterior

private theorem sources {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) : Nonempty (realizedChoices D) := by
  obtain ⟨A,hA,_⟩ := Marked.realizedRankFamilyV4 D K trial dom
  exact ⟨⟨A,hA⟩⟩

theorem originalSingleBorel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    Measurable (fun x : SingleForkExterior => activeSplitCorner D .oneOriginal x.val x.val colors t full) := by
  have available := sources dom
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  convert measurable_single dom g singleForkFamily colors t full using 1
  funext x
  let packet := singleForkScheduledChoice A.val g x
  have selected : Nonempty (singleForkAppendsChoice D x.val) := ⟨packet⟩
  obtain ⟨R,names,_⟩ := forkBase_relabel Marked.compensatedSourcePrunedRecordV3.2.1
    x.property.1 x.property.2 (Classical.choice selected) packet
  simp only [activeSplitCorner,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
  exact singleRead_relabel dom g R names colors t full

theorem originalSingle_on_taylorDomain {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (priced : TaylorPriceDomain D .oneOriginal j d π) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    AEStronglyMeasurable (fun z => activeSplitCorner D .oneOriginal z.1 z.2 colors t full) π := by
  have emb := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : Level)) (b := 1))
  obtain ⟨f,hf,he⟩ := emb.exists_measurable_extend (originalSingleBorel dom colors t full)
    (fun _ => ⟨(0 : ℝ)⟩)
  refine (hf.comp measurable_fst).aestronglyMeasurable.congr (priced.2.1.mono ?_)
  intro z hz
  rcases (show prescribedOriginal D z.1 ∧ z.1 = z.2 from hz) with ⟨h,diag⟩
  exact (congrFun he ⟨z.1,h.1.1,h.1.2⟩).trans
    (congrArg (fun q => activeSplitCorner D .oneOriginal z.1 q colors t full) diag)

theorem protectedScheduledBorel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    Measurable (fun z : OrderedProtectedExterior D =>
      protectedRead D A (scheduledProtectedEndpointPacket g z.property).val.base z.val.2 colors t full) := by
  let x (z : OrderedProtectedExterior D) := protectedEndpointExterior z.val.1 z.val.2 z.property
  let f (strict : Bool) (a : Exterior) :=
    protectedRead D A ((phaseFamily strict).history a) a.val.2 colors t full
  have he (z : OrderedProtectedExterior D) :
      protectedRead D A (scheduledProtectedEndpointPacket g z.property).val.base z.val.2 colors t full =
      if z.val.2 < z.val.1 then f true (x z) else f false (x z) := by
    rw [scheduledProtectedEndpointPacket_eq_append g z.property]
    calc
      _ = f (decide (z.val.2 < z.val.1)) (x z) := by
        exact congrArg (fun q => protectedRead D A ((phaseFamily _).history (x z)) q colors t full)
          (protectedEndpointExterior_earlier z.property).symm
      _ = _ := by split_ifs with h <;> simp [h]
  simp_rw [he]
  have phase (b : Bool) : Measurable (f b) :=
    measurable_protected dom g (phaseFamily b) (fun a : Exterior => a.val.2) measurable_subtype_coe.snd colors t full
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe.snd measurable_subtype_coe.fst)
    ((phase true).comp (measurable_protectedEndpointExterior D))
    ((phase false).comp (measurable_protectedEndpointExterior D))

end SKUpper.Route.TaylorSplitExterior
