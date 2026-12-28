module
public import WeakClock
public import HeatSmallSlots
public import HeatPrunePairMoment
public import HeatChartRemainder

@[expose] public section

open Set MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape CompactTree SKSharp.Thermal SKSharp.Path

variable {X : Type} (D : Trial)

theorem castConfiguration_symm {n N : ℕ} (h : N=n) (u : Configuration N) :
    CompactRow.castConfiguration h.symm (CompactRow.castConfiguration h u)=u := by
  subst n
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem trialNamedEndpoint_trim {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ) (T U : CompactTree X)
    (ho : T.orderedForks) (ht : ∀ x∈M, T.labels.count x=1) (hU : T.trimKeep (fun x => x∈M)=some U) :
    namedTrialEndpoint D hρ.1 M F T = namedTrialEndpoint D hρ.1 M F U := by
  let Q := CompactRow.ofTrial D hn hρ clock
  let G (v : Assignment (Configuration (n+1)) M) := F (fun i => CompactRow.castConfiguration hN.symm (v i))
  have hQ := Q.trimmed_namedEndpoint D.profile.val D.profile.property hν M G T U ho ht hU
  rw [CompactRow.ofTrial_namedEndpoint D hn hN hρ clock,CompactRow.ofTrial_namedEndpoint D hn hN hρ clock] at hQ
  simpa only [G,castConfiguration_symm] using hQ

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem trialNamedEndpoint_pairFork (hρ : 0<D.ρ) (q : Level) {x y : X} (hxy : x≠y)
    (M : Finset X) (hx : x∈M) (hy : y∈M) (F : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (fun a => F (readAssignment a x,readAssignment a y)) (pairSlot q x y) =
      ∫ ω, F ω.2 ∂replicaLaw D q := by
  let T := pairSlot q x y
  let S := (shapeOf T).1
  let v := (shapeOf T).2
  let B := trialCompleted D hρ
  let P := spinLaw B D.profile.val D.s pairStarShape (q,((),((),())))
  have hf : Measurable F := measurable_of_finite _
  unfold namedTrialEndpoint endpointValue
  change (∫ z, F (readAssignment (readNames M S z) x,readAssignment (readNames M S z) y)
    ∂spinLaw B D.profile.val D.s S (mapClocks id S (CompactShape.clip (0:ClockLevel) S v))) = _
  have hClock : clockOrdered (0:ClockLevel) S v := pairSlot_ordered (show (0:ClockLevel)≤q from q.property.1) x y
  have hClip : CompactShape.clip (0:ClockLevel) S v=v := clip_eq S _ _ hClock
  rw [hClip,mapClocks_id]
  have hLaw : spinLaw B D.profile.val D.s S v = P := rfl
  rw [hLaw]
  have hRead (z : Outcome (Configuration D.N) S) :
      F (readAssignment (readNames M S z) x,readAssignment (readNames M S z) y)=F (pairStarRead z) := by
    rw [read_mem _ hx,read_mem _ hy]
    exact congrArg₂ (fun a b => F (a,b)) (readPairSlot_left q hxy z) (readPairSlot_right q hxy z)
  simp_rw [hRead]
  change (∫ z : Outcome (Configuration D.N) pairStarShape, F (pairStarRead z) ∂P) = _
  rw [← integral_map pairStarRead_measurable.aemeasurable hf.aestronglyMeasurable,
    show P.map pairStarRead = (replicaLaw D q).map Prod.snd from pairStar_map_eq_replica D hρ q,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

set_option backward.isDefEq.respectTransparency false in

theorem trialNamedEndpoint_pair {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup) {x y : X} (hxy : x≠y)
    (hx : x∈T.labels) (hy : y∈T.labels) (hS : ¬T.shareLeaf x y) (F : PairSpin D → ℝ) :
    let M : Finset X := {x,y}
    namedTrialEndpoint D hρ.1 M (fun a => F (readAssignment a x,readAssignment a y)) T =
      ∫ ω, F ω.2 ∂replicaLaw D (T.sharedLevel x y) := by
  let Q := CompactRow.ofTrial D hn hρ clock
  let M : Finset X := {x,y}
  let G (v : Assignment (Configuration D.N) M) := F (readAssignment v x,readAssignment v y)
  let keep (z : X) := z∈M
  let _ : DecidablePred keep := fun z => Classical.propDecidable (keep z)
  have hs (z : X) (hz : z∈M) : z∈T.labels := by
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · have e := Finset.mem_singleton.mp hz
      exact e.symm ▸ hy
  have hCt (z : X) (hz : z∈M) : T.labels.count z=1 := count_eq_one_of_mem hd (hs z hz)
  have hxM : x∈M := Finset.mem_insert_self ..
  have hyM : y∈M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hNZ : T.labels.filter keep≠0 := by
    intro h
    have h' : x∈T.labels.filter keep := mem_filter.mpr ⟨hx,hxM⟩
    rw [h] at h'
    exact notMem_zero _ h'
  cases he : T.trimKeep keep with
  | none => exact False.elim (hNZ (trimKeep_none_label_filter _ T he))
  | some U =>
    have hf := trimKeep_facts keep 0 T ho U he
    have hm (z : X) : z∈U.labels ↔ z∈M := by
      rw [hf.labels,mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hs z h,h⟩⟩
    have hUn : U.labels.Nodup := hf.labels.symm ▸ hd.filter _
    have hxyN : (x ::ₘ y ::ₘ 0).Nodup := by simp [hxy]
    have hU : U.labels=x ::ₘ y ::ₘ 0 := by
      apply le_antisymm ((Multiset.le_iff_subset hUn).mpr ?_) ((Multiset.le_iff_subset hxyN).mpr ?_)
      · intro z hz
        have hZ : z∈({x,y} : Finset X) := (hm z).mp hz
        simpa only [mem_cons,notMem_zero,or_false,Finset.mem_insert,Finset.mem_singleton] using hZ
      · intro z hz
        have hZ : z∈({x,y} : Finset X) := by
          simpa only [mem_cons,notMem_zero,or_false,Finset.mem_insert,Finset.mem_singleton] using hz
        exact (hm z).mpr hZ
    have hg := Q.trimmed_pair_geometry D.profile.val D.profile.property hν (fun x => x∈M) T U ho
      hxM hyM (hCt x hxM) (hCt y hyM) he
    have hR := U.reduced_binary hf.reduced hxy hU (fun h => hS (hg.1.mpr h))
    change namedTrialEndpoint D hρ.1 M G T = _
    rw [trialNamedEndpoint_trim D hn hN hρ clock hν M G T U ho hCt he]
    have hE : namedTrialEndpoint D hρ.1 M G U = namedTrialEndpoint D hρ.1 M G (pairSlot (U.sharedLevel x y) x y) :=
      Rearranged.endpoint_eq (trialCompleted D hρ.1) D.profile.val D.s id (fun _ z => G (fun i => z i.val)) hR hUn rfl
    rw [hE,← hg.2]
    exact trialNamedEndpoint_pairFork D hρ.1 _ hxy M hxM hyM F

end
end SKSharp.Heat.Spine
