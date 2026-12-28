module
public import KSpinePairWeight
public import KSpinePairPartition
public import KScalarOutsidePairReadout

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Multiset CompactTree

variable {X : Type}

mutual
  theorem CompactTree.trimKeep_eq_none_of_none_kept (keep : X → Prop) (T : CompactTree X)
      (h : ∀ x∈T.labels,¬keep x) : T.trimKeep keep=none := by
    cases T with
    | leaf A =>
      have hA : A.filter keep=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        obtain ⟨hl,hk⟩ := Multiset.mem_filter.mp hx
        exact h x hl hk
      rw [CompactTree.trimKeep,hA,ite_eq_left rfl]
    | fork q cs =>
      exact show (match cs.trimKeep keep with
        | .nil => none
        | .cons T .nil => some T
        | .cons T (.cons U us) => some (.fork q (.cons T (.cons U us))))=none from by
          rw [CompactForest.trimKeep_eq_nil_of_none_kept keep cs h]
  termination_by structural T

  theorem CompactForest.trimKeep_eq_nil_of_none_kept (keep : X → Prop) (cs : CompactForest X)
      (h : ∀ x∈forestLabels cs,¬keep x) : cs.trimKeep keep=.nil := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      rw [CompactForest.trimKeep,CompactTree.trimKeep_eq_none_of_none_kept keep T
        (fun x hx => h x (mem_add.mpr (.inl hx))),
        CompactForest.trimKeep_eq_nil_of_none_kept keep ts (fun x hx => h x (mem_add.mpr (.inr hx)))]
  termination_by structural cs
end

theorem Spine.trim_plug_congr (S : Spine X) (keep : X → Prop) (T U : CompactTree X)
    (h : T.trimKeep keep=U.trimKeep keep) : (S.plug T).trimKeep keep=(S.plug U).trimKeep keep := by
  induction S with
  | hole => exact h
  | fork q L S R ih =>
    simp only [Spine.plug,Deletion.trim_fork,Spine.trim_append,CompactForest.trimKeep,ih]

mutual
  theorem CompactTree.trimKeep_congr_on_labels (keep keep' : X → Prop) (T : CompactTree X)
      (h : ∀ z∈T.labels,keep z↔keep' z) : T.trimKeep keep=T.trimKeep keep' := by
    cases T with
    | leaf A =>
      have he : A.filter keep=A.filter keep' := Multiset.filter_congr h
      simp only [CompactTree.trimKeep,he]
    | fork p cs => simp only [CompactTree.trimKeep,CompactForest.trimKeep_congr_on_labels keep keep' cs h]
  termination_by structural T

  theorem CompactForest.trimKeep_congr_on_labels (keep keep' : X → Prop) (cs : CompactForest X)
      (h : ∀ z∈forestLabels cs,keep z↔keep' z) : cs.trimKeep keep=cs.trimKeep keep' := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      rw [CompactForest.trimKeep,CompactForest.trimKeep,
        CompactTree.trimKeep_congr_on_labels keep keep' T (fun z hz => h z (mem_add.mpr (.inl hz))),
        CompactForest.trimKeep_congr_on_labels keep keep' ts (fun z hz => h z (mem_add.mpr (.inr hz)))]
  termination_by structural cs
end

theorem CompactTree.trimKeep_one_selected (T : CompactTree X) (hO : T.orderedForks) (hn : T.labels.Nodup)
    (x : X) (hx : x∈T.labels) (keep : X → Prop) (hk : ∀ z∈T.labels,keep z ↔ z=x) :
    T.trimKeep keep=some (CompactTree.twig x) := by
  have he : T.trimKeep keep=T.trimKeep (fun z => z∈({x}:Finset X)) := by
    have h : ∀ z ∈ T.labels,keep z↔z∈({x}:Finset X) := fun z hz => (hk z hz).trans Finset.mem_singleton.symm
    exact CompactTree.trimKeep_congr_on_labels keep (fun z => z∈({x}:Finset X)) T h
  obtain ⟨V,hV,hVl,_,hVr,_⟩ := T.trim_selected hO hn {x} (Finset.singleton_nonempty x)
    (fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hx)
  rw [he,hV,CompactTree.reduced_singleton hVr x (by simpa using hVl)]

end
end SKSharp.Heat

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar Multiset

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

theorem scalarClockResponse_trim_congr (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T U : CompactTree (Name O)) (hT : T.orderedForks) (hU : U.orderedForks)
    (hTN : T.labels.Nodup) (hUN : U.labels.Nodup)
    (hTM : ∀ z∈movingObserved a b i,z∈T.labels) (hUM : ∀ z∈movingObserved a b i,z∈U.labels)
    (he : T.trimKeep (fun z => z∈movingObserved a b i)=U.trimKeep (fun z => z∈movingObserved a b i)) :
    scalarClockResponse D clock ht G i T=scalarClockResponse D clock ht G i U := by
  let M := movingObserved a b i
  have hM : M.Nonempty := ⟨mark i false,movingObserved_mark a b i false⟩
  obtain ⟨V,hV,_,_,_,_⟩ := T.trim_selected hT hTN M hM hTM
  exact (scalarClockResponse_trim D clock ht G a b hG i T V hT hTN hTM hV).trans
    (scalarClockResponse_trim D clock ht G a b hG i U V hU hUN hUM (he.symm.trans hV)).symm

theorem movingObserved_old_pair_notMem (a b : O) (i : ℕ) :
    (.inl a : Name O)∉movingObserved a b i ∧ (.inl b : Name O)∉movingObserved a b i := by
  unfold movingObserved
  exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
    fun h => (Finset.mem_erase.mp h).1 rfl⟩

theorem scalarClockResponse_exterior_fixed (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (S : Spine (Name O)) (q : ClockLevel) (T : CompactTree (Name O)) (hT : T.orderedForks)
    (hTP : T=S.plug (scalarPairTree (.inl a) (.inl b) q)) (hL : T.labels=(active {i}).val) :
    scalarClockResponse D clock ht G i T=scalarClockResponse D clock ht G i (S.plug (.leaf 0)) := by
  let P := scalarPairTree (.inl a : Name O) (.inl b) q
  let M := movingObserved a b i
  have hn : T.labels.Nodup := hL.symm ▸ (active {i}).nodup
  have hM : ∀ z∈M,z∈T.labels := fun z hz => hL.symm ▸ movingObserved_subset a b i hz
  have hGone : ∀ z∈P.labels,z∉M := by
    intro z hz
    simp only [P,scalarPairTree_labels,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
    rcases hz with rfl|rfl
    · exact (movingObserved_old_pair_notMem a b i).1
    · exact (movingObserved_old_pair_notMem a b i).2
  have hLeaf : Before (S.cut 0) (.leaf (0:Multiset (Name O))) := by rintro _ _ ⟨⟩
  apply scalarClockResponse_trim_congr D clock ht G a b hG i T (S.plug (.leaf 0)) hT
    (S.strict_plug_replace P (.leaf 0) 0 (hTP ▸ hT) trivial hLeaf) hn
  · rw [hTP,Spine.plug_labels] at hn
    simpa only [Spine.plug_labels,CompactTree.labels,add_zero] using (nodup_add.mp hn).1
  · exact hM
  · intro z hz
    have hzT := hM z hz
    rw [hTP,Spine.plug_labels] at hzT
    rw [Spine.plug_labels,CompactTree.labels,add_zero]
    exact (mem_add.mp hzT).resolve_right (fun h => hGone z h hz)
  · rw [hTP]
    apply S.trim_plug_congr
    rw [CompactTree.trimKeep_eq_none_of_none_kept _ _ hGone]
    simp [CompactTree.trimKeep]

theorem scalarClockResponse_one_inside_fixed (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (S : Spine (Name O)) (U : CompactTree (Name O)) (hU : U.orderedForks)
    (hT : (S.plug U).orderedForks) (hL : (S.plug U).labels=(active {i}).val)
    (e : Bool) (hUL : U.labels=mark i e ::ₘ (.inl a : Name O) ::ₘ .inl b ::ₘ 0) :
    scalarClockResponse D clock ht G i (S.plug U)=scalarClockResponse D clock ht G i (S.plug (.twig (mark i e))) := by
  let x : Name O := mark i e
  let M := movingObserved a b i
  have hn : (S.plug U).labels.Nodup := hL.symm ▸ (active {i}).nodup
  have hSides := nodup_add.mp (show (S.labels+U.labels).Nodup from (S.plug_labels U) ▸ hn)
  have hM : ∀ z∈M,z∈(S.plug U).labels := fun z hz => hL.symm ▸ movingObserved_subset a b i hz
  have hKeep : ∀ z∈U.labels,z∈M↔z=x := by
    intro z hz
    rw [hUL] at hz
    simp only [mem_cons,notMem_zero,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact iff_of_true (movingObserved_mark a b i e) rfl
    · exact iff_of_false (movingObserved_old_pair_notMem a b i).1 (by simp [x,mark])
    · exact iff_of_false (movingObserved_old_pair_notMem a b i).2 (by simp [x,mark])
  have hx : x∈U.labels := by rw [hUL]; exact mem_cons_self _ _
  have hxN : x∉S.labels := fun h => (Multiset.disjoint_left.mp hSides.2.2 h) hx
  have hTwig : Before (S.cut 0) (.twig x) := by rintro _ _ ⟨⟩
  apply scalarClockResponse_trim_congr D clock ht G a b hG i (S.plug U) (S.plug (.twig x)) hT
    (S.strict_plug_replace U (.twig x) 0 hT trivial hTwig) hn
  · rw [Spine.plug_labels,CompactTree.twig,CompactTree.labels,add_cons,add_zero]
    exact nodup_cons.mpr ⟨hxN,hSides.1⟩
  · exact hM
  · intro z hz
    have hzT := hM z hz
    rw [Spine.plug_labels] at hzT ⊢
    rcases mem_add.mp hzT with h|h
    · exact mem_add.mpr (.inl h)
    · exact mem_add.mpr (.inr (by
        have he := (hKeep z h).mp hz
        exact he.symm ▸ (by simp [CompactTree.twig,CompactTree.labels] : x∈(CompactTree.twig x).labels)))
  · apply S.trim_plug_congr
    rw [CompactTree.trimKeep_one_selected U hU hSides.2.1 x hx (fun z => z∈M) hKeep]
    simp only [CompactTree.twig,CompactTree.trimKeep]
    have hxM : x∈movingObserved a b i := movingObserved_mark a b i e
    have hN : (x ::ₘ (0 : Multiset (Name O)))≠0 := by simp
    have he : (@Multiset.filter _ (fun z => z∈movingObserved a b i)
        (fun z => Classical.propDecidable (z∈movingObserved a b i)) (x ::ₘ 0))=x ::ₘ 0 :=
      (@Multiset.filter_eq_self _ (fun z => z∈movingObserved a b i) (fun z => Classical.propDecidable (z∈movingObserved a b i)) _).mpr (fun z hz => by
        have hEq : z=x := by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using hz
        exact hEq.symm ▸ hxM)
    rw [he,ite_eq_right hN]

end
end SKSharp.Heat.Sites
