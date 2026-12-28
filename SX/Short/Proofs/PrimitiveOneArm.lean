module
public import SX.Short.Statements.PrimitiveArms

namespace SKSharp.Heat.Sites
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup Multiset
open scoped Classical BigOperators ENNReal
open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic MarkedNames Cavity
open SKSharp.Heat.Placement

variable {X : Type}

private theorem oneArm_freeSlot {a : ClockLevel} {T : CompactTree X} {l : List (X × ClockLevel)}
    {R : Route X} (h : Unused a T l) (hR : R ∈ routes a l T) {q : ClockLevel} (hq : q ∈ R.freeSlots) :
    q ∈ l.map Prod.snd ∧ q ≠ a ∧ q ∉ T.forkNodes := by
  have hm := (freeSlots_sub hR).subset hq
  obtain ⟨z, hz, hzq⟩ := List.mem_map.mp hm
  subst hzq
  exact ⟨hm, (h.2 z hz).1, (h.2 z hz).2⟩

private theorem oneArm_prod_sq {ι : Type} (B : Finset ι) (hB : B.Nonempty) (b : ℝ) (hb : 0 ≤ b)
    (c f : ι → ℝ) (hc : ∀ i ∈ B, |c i| ≤ b) (hf : ∀ i ∈ B, |c i| ≤ |f i|) :
    ∏ i ∈ B, (c i)^2 ≤ b^(2*(B.card-1)) * ∑ i ∈ B, |f i|^2 := by
  obtain ⟨i0, hi0⟩ := hB
  have hsq : ∀ i ∈ B, (c i)^2 ≤ b^2 := fun i hi => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hc i hi) 2
    rwa [sq_abs] at h
  have h2 : ∀ i ∈ B, (c i)^2 ≤ |f i|^2 := fun i hi => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf i hi) 2
    rwa [sq_abs] at h
  have hprod : ∏ i ∈ B, (c i)^2 = (c i0)^2 * ∏ i ∈ B.erase i0, (c i)^2 :=
    (Finset.mul_prod_erase B (fun i => (c i)^2) hi0).symm
  have herase : ∏ i ∈ B.erase i0, (c i)^2 ≤ ∏ i ∈ B.erase i0, b^2 :=
    Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i hi => hsq i (Finset.mem_of_mem_erase hi))
  rw [Finset.prod_const, Finset.card_erase_of_mem hi0, ← pow_mul] at herase
  have hsum : (c i0)^2 ≤ ∑ i ∈ B, |f i|^2 :=
    (h2 i0 hi0).trans (Finset.single_le_sum (f := fun i => |f i|^2) (fun i _ => sq_nonneg _) hi0)
  rw [hprod]
  calc (c i0)^2 * ∏ i ∈ B.erase i0, (c i)^2
      ≤ (c i0)^2 * b^(2*(B.card-1)) := mul_le_mul_of_nonneg_left herase (sq_nonneg _)
    _ = b^(2*(B.card-1)) * (c i0)^2 := mul_comm _ _
    _ ≤ b^(2*(B.card-1)) * ∑ i ∈ B, |f i|^2 := mul_le_mul_of_nonneg_left hsum (pow_nonneg hb _)

set_option maxHeartbeats 1000000 in
private theorem oneArm_site (D : Trial) {O : Type} [Fintype O] {n k : ℕ}
    (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (S : Spine (Name O)) {u v : Level} (hS : S.ordered u) (hcut : S.cut u≤v)
    (T : Fin k → CompactTree (Name O)) (A : Labels)
    (hT : (S.plug (.fork v (indexedForest T))).labels=(active (O := O) A).val)
    (ho : (S.plug (.fork v (indexedForest T))).orderedForks)
    (hOff : ∀ i∈A,(S.plug (.fork v (indexedForest T))).sharedLevel (mark i false) (mark i true)≠v)
    (j : Fin k) (hj : j∈usedChildren T A (fun i => mark i false) (fun i => mark i true))
    (b : ℝ) (hb : 0 ≤ b)
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ)
    (hF : ∀ i∈A,∀ σ τ,|F i σ τ|≤|sitePairPayoff D (S.plug (.fork v (indexedForest T))) i σ τ|)
    (hFb : ∀ i∈A,∀ σ τ,|F i σ τ|≤b) :
    sideArmEnergy D (T j) (armProduct D S T A (fun i => mark i false) (fun i => mark i true) F j)
      (trialSideMass D S) v ≤
      b^(2*((armPairSet T A (fun i => mark i false) (fun i => mark i true) j).card-1)) *
        ∑ i ∈ armPairSet T A (fun i => mark i false) (fun i => mark i true) j,
          productReplicaPower D 2 (S.plug (.fork v (indexedForest T))) i := by
  let U := S.plug (.fork v (indexedForest T))
  let B := armPairSet T A (fun i => mark i false) (fun i => mark i true) j
  change sideArmEnergy D (T j) _ _ v ≤ b^(2*(B.card-1)) * ∑ i ∈ B, productReplicaPower D 2 U i
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hB : B.Nonempty := armPairSet_nonempty T A _ _ hj
  have hN' : U.labels.Nodup := hT ▸ (active A).nodup
  have hc : clockOrdered 0 (shapeOf U).1 (shapeOf U).2 := Sites.forward 0 U (Deletion.from_strict ho)
  have hA (i : ℕ) (hi : i∈A) (c : Bool) : mark i c∈U.labels := hT ▸ (active_mark A i c).mpr hi
  rw [sideArmEnergy_eq_pairSquares D hρ.1 S hS hcut T j hN' hc A _ _ F
    (fun i hi => ⟨hA i hi false,hA i hi true⟩) hOff]
  let V := (shapeOf U).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s V (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) V
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let f (z : Outcome (Configuration D.N) V) :=
    ∏ i ∈ B,(F i (readName V z (mark i false)) (readName V z (mark i true)))^2
  let g (i : ℕ) (z : Outcome (Configuration D.N) V) :=
    |markedFluctuation D i U (readName V z)|^2
  change (∫ z,f z ∂P) ≤ b^(2*(B.card-1)) * ∑ i ∈ B, productReplicaPower D 2 U i
  have hPoint (z : Outcome (Configuration D.N) V) : f z ≤ b^(2*(B.card-1)) * ∑ i ∈ B, g i z := by
    have h1 : ∀ i ∈ B, |F i (readName V z (mark i false)) (readName V z (mark i true))|
        ≤ |markedFluctuation D i U (readName V z)| := fun i hi => by
      rw [← sitePairPayoff_marked]
      exact hF i (hBA hi) _ _
    have h2 : ∀ i ∈ B, |F i (readName V z (mark i false)) (readName V z (mark i true))| ≤ b :=
      fun i hi => hFb i (hBA hi) _ _
    exact oneArm_prod_sq B hB b hb _ _ h2 h1
  refine (integral_mono Integrable.of_finite Integrable.of_finite hPoint).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact fluctuationPower_read D hn hN hρ clock hν U ho hT (hBA hi) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem oneArm_panel (D : Trial) {O : Type} [Fintype O] {n k : ℕ}
    (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ q, freeMeasure D {q}=0) (b : ℝ) (hb : 0 ≤ b)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)}
    (hf : Frame V p T a c (U.concat S) B)
    (hp : p∈T.forkNodes) (hu : U.avoidsWindow ↑T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    (σ τ : Times) (hσ : σ 1=1) (hτ : τ 1=1) (h : ∀ q∉T.forkNodes,τ q=σ q)
    (ho : (V.retimeClocks τ).orderedForks) (A : Labels) (hA : V.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∉T.forkNodes)
    (hOff : ∀ i∈A,τ (V.sharedLevel (mark i false) (mark i true))≠τ p)
    (j : Fin k) (hj : j∈usedChildren (fun j => (B j).retimeClocks σ) A (fun i => mark i false) (fun i => mark i true)) :
    sideArmEnergy D ((B j).retimeClocks σ)
      (armProduct D (U.retimeClocks σ) (fun j => (B j).retimeClocks σ) A
        (fun i => mark i false) (fun i => mark i true)
        (fun i x y => SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)) j)
      (trialSideMass D (U.retimeClocks σ)) (τ p) ≤
      b^(2*((armPairSet (fun j => (B j).retimeClocks σ) A (fun i => mark i false) (fun i => mark i true) j).card-1)) *
        ∑ i ∈ armPairSet (fun j => (B j).retimeClocks σ) A (fun i => mark i false) (fun i => mark i true) j,
          productReplicaPower D 2 (V.retimeClocks τ) i := by
  let U₀ := U.retimeClocks σ
  let C (j : Fin k) := (B j).retimeClocks σ
  let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
  let R := S.retimeClocks τ
  let W := U₀.concat R
  have hV : V.retimeClocks τ = W.plug (.fork (τ p) (indexedForest C)) := hf.retime hu h
  have hW := physical_frame_order W (τ p) C (hV ▸ ho)
  have hN' : W.labels.Nodup := by
    have hn' : (W.plug (.fork (τ p) (indexedForest C))).labels.Nodup := by
      rw [← hV, CompactTree.retime_labels]
      exact hf.names
    rw [Spine.plug_labels, Multiset.nodup_add] at hn'
    exact hn'.1
  have hBound (i : ℕ) (hi : i∈A) (c' : Bool) : mark i c'∈V.labels := hA ▸ (active_mark A i c').mpr hi
  have hPrefix (i : ℕ) (hi : i∈armPairSet C A (fun i => mark i false) (fun i => mark i true) j) :
      (activeChild C (mark i false)=some j ∨ mark (O := O) i false∈U₀.labels) ∧
      (activeChild C (mark i true)=some j ∨ mark (O := O) i true∈U₀.labels) := by
    obtain ⟨ha,hb'⟩ := Finset.mem_filter.mp hi
    exact Frame.retimed_pairChild_prefix V T U S B hf hp hs σ (hBound i ha false) (hBound i ha true)
      (hFresh i ha) j hb'
  have hArm (ζ : SideOutcome D.N W) :
      armProduct D U₀ C A (fun i => mark i false) (fun i => mark i true) f j (sidePrefix U₀ R ζ) =
        armProduct D W C A (fun i => mark i false) (fun i => mark i true) f j ζ :=
    (armProduct_eq_prefix D U₀ R hN' C A _ _ f j hPrefix ζ).symm
  have hEq (i : ℕ) (hi : i∈A) : sitePairPayoff D (V.retimeClocks σ) i = sitePairPayoff D (V.retimeClocks τ) i :=
    sitePairPayoff_retime_fixed D V σ τ hσ hτ i (h _ (hFresh i hi)).symm
  show sideArmEnergy D (C j) (armProduct D U₀ C A (fun i => mark i false) (fun i => mark i true) f j)
      (trialSideMass D U₀) (τ p) ≤
      b^(2*((armPairSet C A (fun i => mark i false) (fun i => mark i true) j).card-1)) *
        ∑ i ∈ armPairSet C A (fun i => mark i false) (fun i => mark i true) j,
          productReplicaPower D 2 (V.retimeClocks τ) i
  rw [sideArmEnergy_prefix D U₀ R (U₀.prefix_order_cut R hW.1).1 hW.1]
  simp_rw [hArm]
  have hA' : (W.plug (.fork (τ p) (indexedForest C))).labels=(active (O := O) A).val := by
    rw [← hV, CompactTree.retime_labels]
    exact hA
  have hOff' (i : ℕ) (hi : i∈A) :
      (W.plug (.fork (τ p) (indexedForest C))).sharedLevel (mark i false) (mark i true)≠τ p := by
    rw [← hV, retime_sharedLevel τ hτ]
    exact hOff i hi
  have e := oneArm_site D hn hN hρ clock hν W hW.1 hW.2.1 C A hA' (hV ▸ ho) hOff' j hj b hb f
    (fun i hi x y => by rw [← hV, ← hEq i hi]; exact clip_abs_le_input hb)
    (fun i _ x y => clip_abs_bound hb)
  rw [← hV] at e
  exact e

set_option maxHeartbeats 1000000 in
open SKSharp.Primitive in
private theorem oneArm_main : OneArmStatement := by
  unfold OneArmStatement
  intro β r o Z _ T d R hfw σ u
  unfold Framework at hfw
  obtain ⟨-, hM0, hR, hNames⟩ := hfw
  have hM : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hM0
  have hRr : R ∈ routes 0 T.L T.tree := (List.mem_filter.mp hR).1
  have hfree : allFree o R := of_decide_eq_true (List.mem_filter.mp hR).2
  have hpiv : T.pivotStamp ∈ T.tree.forkNodes := hM.pivot
  have htop : (1 : ClockLevel) ∉ T.tree.forkNodes := hM.top
  have hτ1 : T.atTime (d.x u.z₀) σ 1 = 1 := panelAt_at_top T.tree _ _ htop
  have hτh : ∀ q, q ∉ T.tree.forkNodes →
      T.atTime (d.x u.z₀) σ q = Function.update (Function.update σ (0:ClockLevel) 0) 1 1 q :=
    fun q hq => panelAt_of_nmem T.tree _ _ hq
  have hσ1 : Function.update (Function.update σ (0:ClockLevel) 0) 1 1 1 = 1 := by simp
  have hz := u.ref
  simp only [away, shiftAwaySet, Set.mem_ofPred_eq] at hz
  obtain ⟨hnear, hs0, -⟩ := hz
  have ho : (R.tree.retimeClocks (T.atTime (d.x u.z₀) σ)).orderedForks := And.right hs0
  have hfacts : ∀ i ∈ marksA o, R.tree.sharedLevel (mark i false) (mark i true) ≠ 0 ∧
      R.tree.sharedLevel (mark i false) (mark i true) ≠ 1 ∧
      R.tree.sharedLevel (mark i false) (mark i true) ∉ T.tree.forkNodes := by
    intro i hi
    obtain ⟨hmem, h0, hT⟩ := oneArm_freeSlot T.unused hRr (hfree i hi)
    refine ⟨h0, ?_, hT⟩
    obtain ⟨z, hz, hzq⟩ := List.mem_map.mp hmem
    have hq : R.tree.sharedLevel (mark i false) (mark i true) = z.2 := hzq.symm
    rw [hq]
    exact T.top z hz
  have hEqσ : ∀ i ∈ marksA o, T.atTime (d.x u.z₀) σ (R.tree.sharedLevel (mark i false) (mark i true)) =
      σ (R.tree.sharedLevel (mark i false) (mark i true)) := by
    intro i hi
    obtain ⟨h0, h1, hT⟩ := hfacts i hi
    rw [hτh _ hT, Function.update_of_ne h1, Function.update_of_ne h0]
  have hOff : ∀ i ∈ marksA o, T.atTime (d.x u.z₀) σ (R.tree.sharedLevel (mark i false) (mark i true)) ≠
      T.atTime (d.x u.z₀) σ T.pivotStamp := by
    intro i hi heq
    have hτp : T.atTime (d.x u.z₀) σ T.pivotStamp = T.lift (d.x u.z₀) T.pivotStamp :=
      panelAt_of_mem T.tree _ _ hpiv
    have hp' : T.atTime (d.x u.z₀) σ T.pivotStamp ∈ Icc (d.lo u.z₀) (d.hi u.z₀) := by
      rw [hτp]
      exact u.valid.old_pocket _ hpiv
    apply hnear
    unfold shiftNear
    refine ⟨_, hfree i hi, ?_⟩
    rw [← hEqσ i hi, heq]
    exact hp'
  have hfresh : ∀ i ∈ marksA o, R.tree.sharedLevel (mark i false) (mark i true) ∉ T.tree.forkNodes :=
    fun i hi => (hfacts i hi).2.2
  have hA : R.tree.labels = (active (O := JointName o.h) (marksA o)).val := hNames
  unfold OneArm
  intro i hi
  unfold SKSharp.Primitive.charge
  have hsub : armPairSet (fun j => (u.B j).retimeClocks (Function.update (Function.update σ (0:ClockLevel) 0) 1 1))
      (marksA o) (fun i => mark i false) (fun i => mark i true) i ⊆ marksA o :=
    Finset.filter_subset _ _
  have hsum : ∑ l ∈ armPairSet (fun j => (u.B j).retimeClocks (Function.update (Function.update σ (0:ClockLevel) 0) 1 1))
      (marksA o) (fun i => mark i false) (fun i => mark i true) i,
        productReplicaPower r.D 2 (R.tree.retimeClocks (T.atTime (d.x u.z₀) σ)) l ≤ total o R σ := by
    calc _ = ∑ l ∈ armPairSet (fun j => (u.B j).retimeClocks (Function.update (Function.update σ (0:ClockLevel) 0) 1 1))
          (marksA o) (fun i => mark i false) (fun i => mark i true) i, frozenReplicaCharge r.D R.tree σ 1 l :=
          Finset.sum_congr rfl (fun l hl => by
            have h := frozenReplicaCharge_eq r.D R.tree σ (T.atTime (d.x u.z₀) σ) hτ1 1 l (hEqσ l (hsub hl))
            rw [mul_one] at h
            exact h)
      _ ≤ ∑ l ∈ marksA o, frozenReplicaCharge r.D R.tree σ 1 l :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => frozenReplicaCharge_nonneg r.D R.tree σ 1 l)
      _ = total o R σ := rfl
  have hP := oneArm_panel r.D r.hn r.hN r.ht r.hc (fun q => actualFree_atomless r.clock r.mass q)
    o.b o.pos.le u.frame hpiv u.clean u.tail (Function.update (Function.update σ (0:ClockLevel) 0) 1 1)
    (T.atTime (d.x u.z₀) σ) hσ1 hτ1 hτh ho (marksA o) hA hfresh hOff i hi
  exact hP.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg o.pos.le _))

end
end SKSharp.Heat.Sites

namespace SKSharp.Short.Proofs

public theorem PrimitiveOneArm : SKSharp.Primitive.OneArmStatement :=
  SKSharp.Heat.Sites.oneArm_main

end SKSharp.Short.Proofs
