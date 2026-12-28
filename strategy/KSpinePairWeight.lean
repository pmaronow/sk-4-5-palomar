module
public import KSitesDiagonalRow
public import KMovingSpineChart

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar

variable {X : Type}

private def Spine.clockSlots : Spine X→Finset ClockLevel
  | .hole => ∅
  | .fork p L S R => insert p (CompactTree.forestForkNodes L ∪ S.clockSlots ∪ CompactTree.forestForkNodes R)

private theorem Spine.avoidsWindow_singleton_of_not_mem (S : Spine X) (q : ClockLevel) (hq : q∉S.clockSlots) :
    S.avoidsWindow {q} := by
  have hz (F : CompactForest X) (h : q∉CompactTree.forestForkNodes F) : F.windowForks {q}=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨he,hF⟩ := (CompactForest.mem_windowForks {q} r F).mp hr
    exact h ((Set.mem_singleton_iff.mp he) ▸ hF)
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    simp only [Spine.clockSlots,Finset.mem_insert,Finset.mem_union,not_or] at hq
    refine ⟨fun h => hq.1 (Set.mem_singleton_iff.mp h).symm,hz L hq.2.1.1,ih hq.2.1.2,hz R hq.2.2⟩

theorem Spine.continuous_pairChart_test (S : Spine X) (x y : X) (F : CompactTree X→ℝ)
    (hF : ∀ A : CompactShape X,Continuous (fun q : clocks A => F (CompactShape.realize A q))) :
    Continuous (fun q : ClockLevel => F (S.pairChart x y q)) := by
  let _ : Infinite ClockLevel := Set.Icc.infinite (by norm_num : (0:ℝ)<1)
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset S.clockSlots
  have hS := S.avoidsWindow_singleton_of_not_mem q hq
  have he := continuous_retimeWindow_test F hF q (S.pairChart x y q)
  simp only [S.retimeWindow_pairChart x y {q} q hS (Set.mem_singleton q)] at he
  simpa only [Function.comp_def,kernelLevel_coe] using he.comp
    (continuous_subtype_val : Continuous (fun r : ClockLevel => (r:ℝ)))

end
end SKSharp.Heat

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames SKSharp.Scalar Multiset

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

def descendantPairWeight (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (S : Spine (Name O)) (z : ClockLevel) : ℝ :=
  scalarClockResponse D clock ht G i (S.pairChart (mark i false) (mark i true) z)

omit [Fintype O] in
theorem continuous_descendantPairWeight (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (S : Spine (Name O)) :
    Continuous (descendantPairWeight D clock ht G i S) :=
  S.continuous_pairChart_test _ _ _ (scalarClockResponse_continuous_shape D clock ht G i)

theorem descendantPairWeight_bound (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    ∃ B≥0, ∀ (S : Spine (Name O)) z, ‖descendantPairWeight D clock ht G i S z‖≤B := by
  obtain ⟨B,hB,hf⟩ := (clipped_admissible D ht G i).bdd
  refine ⟨B,hB,fun S z => ?_⟩
  unfold descendantPairWeight scalarClockResponse
  split_ifs
  · exact hf _
  · simpa only [norm_zero] using hB

mutual
  private theorem trim_test_congr {X : Type} (k h : X → Prop) (T : CompactTree X)
      (he : ∀ z ∈ T.labels, k z ↔ h z) : T.trimKeep k=T.trimKeep h := by
    cases T with
    | leaf L =>
      have e : L.filter k=L.filter h := Multiset.filter_congr he
      simp only [CompactTree.trimKeep,e]
    | fork q cs =>
      simp only [CompactTree.trimKeep,forest_trim_test_congr k h cs he]
  termination_by structural T

  private theorem forest_trim_test_congr {X : Type} (k h : X → Prop) (cs : CompactForest X)
      (he : ∀ z ∈ CompactTree.forestLabels cs, k z ↔ h z) : cs.trimKeep k=cs.trimKeep h := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht (z : X) (hz : z∈t.labels) : k z↔h z := he z (Multiset.mem_add.mpr (.inl hz))
      have hs (z : X) (hz : z∈CompactTree.forestLabels ts) : k z↔h z := he z (Multiset.mem_add.mpr (.inr hz))
      simp only [CompactForest.trimKeep,trim_test_congr k h t ht,forest_trim_test_congr k h ts hs]
  termination_by structural cs
end

set_option maxHeartbeats 1900000 in
theorem scalarClockResponse_on_descendant_pair (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (S : Spine (Name O)) (q : ClockLevel) (T : CompactTree (Name O))
    (hT : T=S.pairChart (.inl a) (.inl b) q)
    (ho : T.orderedForks) (hR : T.Reduced) (hl : T.labels=(active ∅).val)
    (U : CompactTree (Name O)) (hUo : U.orderedForks) (hUb : Before (S.cut 0) U)
    (hUL : U.labels=(↑(marks (O := O) i) : Multiset (Name O))+(scalarPairTree (.inl a) (.inl b) q).labels)
    (hSplit : ¬U.shareLeaf (mark i false) (mark i true)) :
    scalarClockResponse D clock ht G i (S.plug U)=
      descendantPairWeight D clock ht G i S (U.sharedLevel (mark i false) (mark i true)) := by
  let x : Name O := mark i false
  let y : Name O := mark i true
  let A : Name O := .inl a
  let B : Name O := .inl b
  let P := scalarPairTree A B q
  let z := U.sharedLevel x y
  let W := scalarPairTree x y z
  let M := movingObserved a b i
  have hTP : T=S.plug P := hT
  have hSP : (S.plug P).orderedForks := hTP ▸ ho
  have hPa : A∈P.labels := by simp [P,scalarPairTree_labels]
  have hPb : B∈P.labels := by simp [P,scalarPairTree_labels]
  have hSbase : (S.plug P).labels.Nodup := hTP ▸ (hl.symm ▸ (active ∅).nodup)
  have hKS (v : Name O) (hv : v∈S.labels) : v∈M := by
    have hm : v∈T.labels := hTP.symm ▸ ((Spine.plug_labels S P).symm ▸ mem_add.mpr (.inl hv))
    have hDis : Disjoint S.labels P.labels := by
      rw [Spine.plug_labels] at hSbase
      exact (nodup_add.mp hSbase).2.2
    have hvA : v≠A := fun e => (Multiset.disjoint_left.mp hDis hv) (e.symm ▸ hPa)
    have hvB : v≠B := fun e => (Multiset.disjoint_left.mp hDis hv) (e.symm ▸ hPb)
    rw [hl] at hm
    cases v with
    | inl v =>
      exact movingObserved_old a b v i (fun he => hvA (congrArg Sum.inl he)) (fun he => hvB (congrArg Sum.inl he))
    | inr v =>
      have hm' : mark v.1 v.2∈active (O := O) ∅ := hm
      exact False.elim (Finset.notMem_empty _ ((active_mark ∅ _ _).mp hm'))
  have hGlob : (S.plug U).labels=(active {i}).val := by
    apply markedTree_insert_labels T (S.plug U) hl
    rw [Spine.plug_labels,hUL,hTP,Spine.plug_labels]
    ac_rfl
  have hGlobO : (S.plug U).orderedForks := S.strict_plug_replace P U 0 hSP hUo hUb
  have hLocalN : U.labels.Nodup := by
    have h := hGlob.symm ▸ (active {i}).nodup
    rw [Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hLocKeep (v : Name O) (hv : v∈U.labels) :
      v∈M ↔ v∈({x,y}:Finset (Name O)) := by
    rw [hUL,scalarPairTree_labels] at hv
    change v∈(x ::ₘ y ::ₘ 0)+(A ::ₘ B ::ₘ 0) at hv
    simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hv
    rcases hv with (h|h)|(h|h) <;> subst v
    · exact iff_of_true (movingObserved_mark a b i false) (Finset.mem_insert_self ..)
    · exact iff_of_true (movingObserved_mark a b i true) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · refine iff_of_false ?_ (by simp [A,x,y,mark])
      unfold M movingObserved
      exact fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 rfl
    · refine iff_of_false ?_ (by simp [B,x,y,mark])
      unfold M movingObserved
      exact fun hv => (Finset.mem_erase.mp hv).1 rfl
  have hU1 : x∈U.labels := by rw [hUL]; simp [marks,x]
  have hU2 : y∈U.labels := by rw [hUL]; simp [marks,y]
  obtain ⟨V,hV,hVL,_,hVR,_⟩ := U.trim_selected hUo hLocalN {x,y}
    (Finset.insert_nonempty _ _) (fun v hv => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hU1
      · exact hU2)
  have hV' : U.trimKeep (fun v => v∈M)=some V := by
    rw [trim_test_congr (fun v => v∈M) (fun v => v∈({x,y}:Finset (Name O))) U hLocKeep]
    exact hV
  have hGeom := U.trim_pair_geometry (fun v=>v∈({x,y}:Finset (Name O))) V hUo
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (count_eq_one_of_mem hLocalN hU1) (count_eq_one_of_mem hLocalN hU2) hV
  have hVL' : V.labels=x ::ₘ y ::ₘ 0 := by simp [hVL,x,y,mark_distinct i]
  have he := V.reduced_binary hVR (mark_distinct i) hVL' (fun h => hSplit (hGeom.1.mpr h))
  have hLocEq : Rearranged V W := by
    rw [←hGeom.2] at he
    exact he
  have hTrim := S.trim_keep_sides P U V (hTP ▸ hR) (fun v => v∈M) hKS hV'
  exact (scalarClockResponse_trim D clock ht G a b hG i _ _ hGlobO (hGlob.symm ▸ (active {i}).nodup)
    (fun v hv => hGlob.symm ▸ movingObserved_subset a b i hv) hTrim).trans
    ((scalarClockResponse_ready D clock ht G i).stable (hLocEq.spine S))

end
end SKSharp.Heat.Sites
