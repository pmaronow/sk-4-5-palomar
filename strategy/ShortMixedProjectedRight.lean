module
public import ShortMixedProjectedRun
public import ShortMixedStampedRun

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow SKSharp.Heat.Placement

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {O : Type}

def mixedSplitGates (i j : ℕ) : List (ClockGate (Name O)) :=
  [(mark i false,mark i true,false),(mark j false,mark j true,true)]

theorem guardedProjectedMixed_eq (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p q : Level) (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) :
    guardedProjectedMixed D ht G p q a b i j M T =
      clockGateProduct (hardClockGate q) (mixedSplitGates i j) T*mixedProjectedCharge D ht G p a b i j M T := by
  unfold guardedProjectedMixed
  by_cases hn : T.labels.Nodup
  · exact ite_eq_left hn
  · simp [mixedProjectedCharge,mixedProjectedMoment,clippedAnchorNamed,hn]

structure RightFrame (X : Type) (names : List X) where
  tree : CompactTree X
  slots : List (X×ClockLevel)
  fresh : slots.map Prod.fst=names
  entrance : ClockLevel
  vertex : ClockLevel
  unused : Unused entrance tree slots
  point : vertex∈tree.forkNodes
  entrance_ne : entrance≠vertex
  top_ne : (1:ClockLevel)≠vertex
  top_preserved : (1:ClockLevel)∉slots.map Prod.snd
  clocks : Times
  atEntrance : clocks entrance=0
  atTop : clocks 1=1

def RightFrame.treeAt {X : Type} {names : List X} (K : RightFrame X names) (q : ClockLevel) : CompactTree X :=
  K.tree.retimeClocks (Function.update K.clocks K.vertex q)

def mixedProjectedRightValue (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p q : Level) (a b : O) (i j : ℕ) (M : Finset (Name O))
    (K : RightFrame (Name O) (marks i++marks j)) : ℝ :=
  stampedRun (.ofFree D.s (freeMeasure D)) K.entrance K.slots K.tree
    (Function.update K.clocks K.vertex q) K.vertex (mixedSplitGates i j)
    (mixedProjectedCharge D ht G p a b i j M)

theorem eventually_ne_const_atRight (p c : ClockLevel) :
    ∀ᶠ q in 𝓝[>] p, c≠q := by
  by_cases h : c=p
  · rw [h]
    filter_upwards [self_mem_nhdsWithin (s := Ioi p)] with q hq
    exact ne_of_lt hq
  · have hp : p∈({c} : Set ClockLevel)ᶜ := by simpa only [mem_compl_iff,mem_singleton_iff] using Ne.symm h
    have hm : ({c} : Set ClockLevel)ᶜ∈𝓝[>] p :=
      nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_compl_singleton hp)
    filter_upwards [hm] with q hq
    exact fun e => hq (mem_singleton_iff.mpr e.symm)

theorem mixedProjectedRun_right_exact (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ p,freeMeasure D {p}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (p q : Level) (a b : O) (i j : ℕ)
    (M : Finset (Name O)) (K : RightFrame (Name O) (marks i++marks j)) :
    Tendsto (fun r : ClockLevel => mixedProjectedRun D ht G p r a b i j M (K.treeAt r)) (𝓝[>] q)
      (𝓝 (mixedProjectedRightValue D ht G p q a b i j M K)) := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let F := mixedProjectedCharge D ht G p a b i j M
  have hF := mixedProjectedCharge_admissible D clock ht G p a b i j M hC hG
  obtain ⟨B,hB,hFb⟩ := hF.bdd
  have hW := CompactWeights.ofFree_bounded D.s ν
  have hWeights := ofFree_continuous D.s hν
  have hCont := continuous_stampedRun_update D.s ν hν K.entrance K.slots K.tree K.unused K.clocks K.vertex K.point
    (mixedSplitGates i j) F (mixedProjectedCharge_cont D clock ht G p a b i j M) B hB hFb
  have hNo : ∀ᶠ r : ClockLevel in 𝓝[>] q,
      ∀ k∈insert 1 K.tree.forkNodes, k≠K.vertex → K.clocks k≠r := by
    apply (Filter.eventually_all_finset (insert 1 K.tree.forkNodes)).mpr
    intro z _
    exact (eventually_ne_const_atRight q (K.clocks z)).mono fun _ h _ => h
  apply hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [hNo] with r hr
  have hAt := run_eq_stamped w hν hW hWeights.1.measurable hWeights.2.measurable
    K.entrance K.slots K.tree K.unused (Function.update K.clocks K.vertex r)
    ((Function.update_of_ne K.top_ne r K.clocks).trans K.atTop)
    K.vertex K.point K.top_preserved ?_ (mixedSplitGates i j) F hF.scalar_treeMeasurable B hB hFb
  · rw [Function.update_of_ne K.entrance_ne,K.atEntrance,K.fresh,Function.update_self] at hAt
    rw [mixedProjectedRun,show K.treeAt r=K.tree.retimeClocks (Function.update K.clocks K.vertex r) from rfl]
    have he : guardedProjectedMixed D ht G p r a b i j M =
        fun U => clockGateProduct (hardClockGate r) (mixedSplitGates i j) U*F U :=
      funext (guardedProjectedMixed_eq D ht G p r a b i j M)
    rw [he]
    exact hAt.symm
  · intro z hz hne
    rw [Function.update_of_ne hne,Function.update_self]
    exact hr z hz hne

theorem mixedProjectedRight_eq_trim (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ z,freeMeasure D {z}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (p q : Level) (hq : q<1)
    (a b : O) (i j : ℕ) (M : Finset (Name O))
    (K J : RightFrame (Name O) (marks i++marks j)) (keep : Name O → Prop)
    (hka : keep (.inl a)) (hkb : keep (.inl b)) (hi : ∀ e,keep (mark i e)) (hj : ∀ e,keep (mark j e))
    (hM : ∀ z∈M,keep z) (hmi : ∀ e,mark i e∈M)
    (hTrim : ∀ᶠ r in 𝓝[>] q, (K.treeAt r).trimKeep keep=some (J.treeAt r) ∧ (K.treeAt r).orderedForks)
    (ha : Sum.inl a∈K.tree.labels)
    (hNames : ∀ z∈M, z∈(↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+K.tree.labels)
    (hN : ((↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+K.tree.labels).Nodup) :
    mixedProjectedRightValue D ht G p q a b i j M K=mixedProjectedRightValue D ht G p q a b i j M J := by
  have hne : (𝓝[>] q).NeBot := nhdsWithin_Ioi_neBot' ⟨1,hq⟩ le_rfl
  let _ := hne
  have h₁ := mixedProjectedRun_right_exact D clock ht hν G hC hG p q a b i j M K
  have h₂ := mixedProjectedRun_right_exact D clock ht hν G hC hG p q a b i j M J
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [hTrim] with r hr
  have he : (K.treeAt r).labels=K.tree.labels := CompactTree.retime_labels _ _
  exact (mixedProjectedRun_trim D clock ht hν G hC hG p r a b i j M (K.treeAt r) (J.treeAt r) hr.2 keep hr.1
    (he.symm ▸ ha) hka hkb hi hj hM hmi (fun z hz => by rw [he]; exact hNames z hz) (by rw [he]; exact hN)).symm

end
end SKSharp.Heat.Sites
