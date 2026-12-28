module
public import HeatCubicHistory

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree MarkedNames Spine Cavity

variable {O Z : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem historyFactor_value_read (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    (F : HistoryFactor Z O) (x : Z)
    (hF : F.left≠F.right) (hS : ¬T.shareLeaf (.inl F.left) (.inl F.right))
    (hQ : T.sharedLevel (.inl F.left) (.inl F.right)=F.clock x) (J : ℝ→ℝ) :
    T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
      (fun z => J (HistoryFactor.value D F x (old z)))=
      ∫ ω,J (centeredOverlap D (F.clock x) ω/F.width) ∂replicaLaw D (F.clock x) := by
  let M := active (O := O) A
  have hL : Sum.inl F.left ∈ M := active_original _ _
  have hR : Sum.inl F.right ∈ M := active_original _ _
  have hD : T.labels.Nodup := hT ▸ M.nodup
  let G (z : Configuration D.N × Configuration D.N) :=
    J ((overlap D.N z.1 z.2-expectedSelfOverlap D (F.clock x))/F.width)
  have he := namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hD (fun e => hF (Sum.inl.inj e))
    (hT ▸ hL) (hT ▸ hR) hS G M hL hR
  rw [hQ] at he
  have hc := Sites.forward 0 T (Deletion.from_strict ho)
  unfold namedTrialEndpoint endpointValue at he
  dsimp only at he
  rw [CompactShape.clip_eq _ _ _ hc,mapClocks_id] at he
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
    (fun z => J (HistoryFactor.value D F x (old z)))=∫ ω,G ω.2 ∂replicaLaw D (F.clock x)
  refine Eq.trans ?_ he
  unfold CompactTree.namedEval
  apply integral_congr_ae (.of_forall fun _ => ?_)
  unfold HistoryFactor.value G old
  rw [read_mem _ hL,read_mem _ hR]

set_option maxHeartbeats 1900000 in
theorem historyTail_read (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    (F : HistoryFactor Z O) (x : Z)
    (hF : F.left≠F.right) (hS : ¬T.shareLeaf (.inl F.left) (.inl F.right))
    (hQ : T.sharedLevel (.inl F.left) (.inl F.right)=F.clock x) (b : ℝ) :
    T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
      (fun z => if b < |HistoryFactor.value D F x (old z)| then (1:ℝ) else 0)=
      (replicaLaw D (F.clock x)).real {ω | b < |centeredOverlap D (F.clock x) ω/F.width|} := by
  let J (v : ℝ) := if b < |v| then (1:ℝ) else 0
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
    (fun z => J (HistoryFactor.value D F x (old z)))=_
  rw [historyFactor_value_read D hn hN hρ clock hν T ho hT F x hF hS hQ J]
  have hMeas : Measurable (centeredOverlap D (F.clock x)) :=
    (measurable_of_finite (fun z : PairSpin D => overlap D.N z.1 z.2-expectedSelfOverlap D (F.clock x))).comp measurable_snd
  let E := {ω | b < |centeredOverlap D (F.clock x) ω/F.width|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hMeas.div_const _).abs
  exact integral_indicator_one hE

end
end SKSharp.Heat.Sites
