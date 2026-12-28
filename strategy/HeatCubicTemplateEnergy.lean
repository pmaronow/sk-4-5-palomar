module
public import HeatCubicTemplateValue

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

@[simp] theorem cut_concat (S R : Spine X) (a : ClockLevel) :
    (S.concat R).cut a=R.cut (S.cut a) := by
  induction S generalizing a with
  | hole => rfl
  | fork q L S V ih => exact ih q

theorem ordered_concat (S R : Spine X) (a : ClockLevel) :
    (S.concat R).ordered a ↔ S.ordered a ∧ R.ordered (S.cut a) := by
  induction S generalizing a with
  | hole => change R.ordered a ↔ True ∧ R.ordered a; exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | fork q L S V ih =>
    change (a≤q ∧ (S.concat R).ordered q) ↔ (a≤q ∧ S.ordered q) ∧ R.ordered (S.cut q)
    rw [ih,and_assoc]

theorem prefix_order_cut (S R : Spine X) {a : ClockLevel} (h : (S.concat R).ordered a) :
    S.ordered a ∧ S.cut a≤(S.concat R).cut a := by
  have he := (ordered_concat S R a).mp h
  rw [cut_concat]
  exact ⟨he.1,R.le_cut he.2⟩

end
end SKSharp.Heat.Spine

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine SKSharp.Heat.Cubic Placement MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n k : ℕ}

set_option maxHeartbeats 1900000 in
theorem panel_prefixArmEnergy_le (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (b : ℝ) (hb : 0≤b)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)} (hf : Frame V p T a c (U.concat S) B)
    (hp : p∈T.forkNodes) (hu : U.avoidsWindow ↑T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    (σ τ : Times) (hσ : σ 1=1) (hτ : τ 1=1) (h : ∀ q∉T.forkNodes,τ q=σ q)
    (ho : (V.retimeClocks τ).orderedForks) (A : Labels) (hA : V.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∉T.forkNodes)
    (hOff : ∀ i∈A,τ (V.sharedLevel (mark i false) (mark i true))≠τ p)
    (j : Fin k) (hj : j∈usedChildren (fun j => (B j).retimeClocks σ) A (fun i => mark i false) (fun i => mark i true)) :
    let U₀ := U.retimeClocks σ
    let C (j : Fin k) := (B j).retimeClocks σ
    let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
    let J := armPairSet C A (fun i => mark i false) (fun i => mark i true) j
    sideArmEnergy D (C j) (armProduct D U₀ C A (fun i => mark i false) (fun i => mark i true) f j)
      (trialSideMass D U₀) (τ p)≤
      ∑ i ∈ J,productReplicaPower D (2*J.card) (V.retimeClocks τ) i := by
  intro U₀ C f J
  let R := S.retimeClocks τ
  let W := U₀.concat R
  have hV : V.retimeClocks τ=W.plug (.fork (τ p) (indexedForest C)) := hf.retime hu h
  have hW := physical_frame_order W (τ p) C (hV ▸ ho)
  have hN' : W.labels.Nodup := by
    have hn' : (W.plug (.fork (τ p) (indexedForest C))).labels.Nodup := by
      rw [←hV,CompactTree.retime_labels]
      exact hf.names
    rw [Spine.plug_labels,Multiset.nodup_add] at hn'
    exact hn'.1
  have hBound (i : ℕ) (hi : i∈A) (b : Bool) : mark i b∈V.labels := hA ▸ (active_mark A i b).mpr hi
  have hPrefix (i : ℕ) (hi : i∈J) :
      (activeChild C (mark i false)=some j ∨ mark (O := O) i false∈U₀.labels) ∧
      (activeChild C (mark i true)=some j ∨ mark (O := O) i true∈U₀.labels) := by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
    exact Frame.retimed_pairChild_prefix V T U S B hf hp hs σ (hBound i ha false) (hBound i ha true) (hFresh i ha) j hb
  have hArm (ζ : SideOutcome D.N W) :
      armProduct D U₀ C A (fun i => mark i false) (fun i => mark i true) f j (sidePrefix U₀ R ζ)=
        armProduct D W C A (fun i => mark i false) (fun i => mark i true) f j ζ :=
    (armProduct_eq_prefix D U₀ R hN' C A _ _ f j hPrefix ζ).symm
  have hEq (i : ℕ) (hi : i∈A) : sitePairPayoff D (V.retimeClocks σ) i=sitePairPayoff D (V.retimeClocks τ) i :=
    sitePairPayoff_retime_fixed D V σ τ hσ hτ i (h _ (hFresh i hi)).symm
  rw [sideArmEnergy_prefix D U₀ R (U₀.prefix_order_cut R hW.1).1 hW.1]
  simp_rw [hArm]
  have hA' : (W.plug (.fork (τ p) (indexedForest C))).labels=(active (O := O) A).val := by
    rw [←hV,CompactTree.retime_labels]
    exact hA
  have hOff' (i : ℕ) (hi : i∈A) :
      (W.plug (.fork (τ p) (indexedForest C))).sharedLevel (mark i false) (mark i true)≠τ p := by
    rw [←hV,retime_sharedLevel τ hτ]
    exact hOff i hi
  have e := cubicArmEnergy_le_replicaPowers D hn hN hρ clock hν W hW.1 hW.2.1 C A hA' (hV ▸ ho)
    hOff' j hj f (fun i hi x y => by
      rw [←hV,←hEq i hi]
      exact clip_abs_le_input hb)
  rw [←hV] at e
  exact e

end
end SKSharp.Heat.Sites
