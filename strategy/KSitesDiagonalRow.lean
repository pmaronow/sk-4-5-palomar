module
public import WeakClock
public import KSitesLinearCell
public import KSitesSpineProjection
public import KScalarMovingTie

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames SKSharp.Scalar Multiset

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

mutual
  private theorem tree_trim_congr {X : Type} (k h : X → Prop) (T : CompactTree X)
      (he : ∀ z ∈ T.labels, k z ↔ h z) : T.trimKeep k=T.trimKeep h := by
    cases T with
    | leaf L =>
      have e : L.filter k=L.filter h := Multiset.filter_congr he
      simp only [CompactTree.trimKeep,e]
    | fork q cs =>
      simp only [CompactTree.trimKeep,forest_trim_congr k h cs he]
  termination_by structural T

  private theorem forest_trim_congr {X : Type} (k h : X → Prop) (cs : CompactForest X)
      (he : ∀ z ∈ CompactTree.forestLabels cs, k z ↔ h z) : cs.trimKeep k=cs.trimKeep h := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht (z : X) (hz : z∈t.labels) : k z↔h z := he z (Multiset.mem_add.mpr (.inl hz))
      have hs (z : X) (hz : z∈CompactTree.forestLabels ts) : k z↔h z := he z (Multiset.mem_add.mpr (.inr hz))
      simp only [CompactForest.trimKeep,tree_trim_congr k h t ht,forest_trim_congr k h ts hs]
  termination_by structural cs
end

theorem scalarClockResponse_trim (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T U : CompactTree (Name O)) (ho : T.orderedForks) (hn : T.labels.Nodup)
    (hM : ∀ z∈movingObserved a b i,z∈T.labels)
    (he : T.trimKeep (fun z => z∈movingObserved a b i)=some U) :
    scalarClockResponse D clock ht G i T=scalarClockResponse D clock ht G i U := by
  let M := movingObserved a b i
  have hf := CompactTree.trimKeep_facts (fun z => z∈M) 0 T ho U he
  have hfl : U.labels=@Multiset.filter (Name O) (fun z => z∈M)
        (fun z => Classical.propDecidable (z∈M)) T.labels := hf.labels
  have huN : U.labels.Nodup := hfl.symm ▸ @Multiset.Nodup.filter _ (fun z => z∈M)
        (fun z => Classical.propDecidable (z∈M)) _ hn
  have hu (z : Name O) (hz : z∈U.labels) : z∈M := by
    exact (@Multiset.mem_filter _ (fun z => z∈M) (fun z => Classical.propDecidable (z∈M)) _ _).mp (hfl ▸ hz) |>.2
  have huM (z : Name O) (hz : z∈M) : z∈U.labels := by
    exact hfl.symm ▸ (@Multiset.mem_filter _ (fun z => z∈M) (fun z => Classical.propDecidable (z∈M)) _ _).mpr ⟨hM z hz,hz⟩
  have he' := U.trimKeep_all_reduced (fun z => z∈M) hf.reduced hu
  have hx := movingObserved_mark a b i false
  have hy := movingObserved_mark a b i true
  have hp := T.trim_pair_geometry (fun z => z∈M) U ho hx hy
    (count_eq_one_of_mem hn (hM _ hx)) (count_eq_one_of_mem hn (hM _ hy)) he
  exact scalarClockResponse_same_trim D clock ht G a b hG i T U ho hf.ordered hn huN hM huM
    (he.trans he'.symm) hp.1

def scalarLinearTieValue (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ClockLevel) : ℝ :=
  scalarClockResponse D clock ht G i (S.plug (scalarPairTree (mark i false) (mark i true) q))*
    (2*GammaPrime (siteScalarBeta D) μ q/(siteScalarBeta D)^2)

set_option maxHeartbeats 2300000 in
theorem scalarLinearTie_eq_value_of_noAtom (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (l q u : ClockLevel) (hq : q∈Ioo l u) (hNoAtom : parisiFreeMeasure μ D.s {q}=0)
    (S : Spine (Name O)) (hS : S.excludesClock q)
    (T : CompactTree (Name O)) (hT : T=S.plug (scalarPairTree (.inl a) (.inl b) q))
    (ho : T.orderedForks) (hR : T.Reduced) (hl : T.labels=(active ∅).val)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0) :
    scalarLinearTie D clock ht G a b i μ T q = scalarLinearTieValue D clock ht G i μ S q := by
  let β := siteScalarBeta D
  let w := nativeScalarWeights μ D.s
  let x : Name O := mark i false
  let y : Name O := mark i true
  let A : Name O := .inl a
  let B : Name O := .inl b
  let P := scalarPairTree A B q
  let W := scalarPairTree x y q
  let F := scalarCovariance β μ (keepPair A B) (keepPair x y)
  let H := scalarClockResponse D clock ht G i
  let M := movingObserved a b i
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hq₀ : (0:ClockLevel)<q := bot_le.trans_lt hq.1
  have hq₁ : q<1 := hq.2.trans_le u.property.2
  have hMass : w.free {q}=0 := hNoAtom
  have hNd : T.labels.Nodup := hl.symm ▸ (active ∅).nodup
  have hxT : x∉T.labels := by rw [hl]; exact fun hz => Finset.notMem_empty _ ((active_mark ∅ i false).mp hz)
  have hyT : y∉T.labels := by rw [hl]; exact fun hz => Finset.notMem_empty _ ((active_mark ∅ i true).mp hz)
  have hxP : x∉P.labels := fun h => hxT (hT.symm ▸ S.mem_plug P h)
  have hyP : y∉P.labels := fun h => hyT (hT.symm ▸ S.mem_plug P h)
  have hyS := S.omitsOutside_of_notMem P y (hT ▸ hyT)
  have hSP : (S.plug P).orderedForks := hT ▸ ho
  have hP := S.strict_plug_split P hSP
  have hc : S.cut 0<q := S.cut_lt_of_strict_plug_fork 0 q _ hSP (fun _ => hq₀)
  have hPre : Before (S.cut 0) P := by
    intro r cs h
    have e : q=r := (CompactTree.fork.inj h).1
    exact e ▸ hc
  have hPa : A∈P.labels := by simp [P,scalarPairTree_labels]
  have hPb : B∈P.labels := by simp [P,scalarPairTree_labels]
  have hSbase : (S.plug P).labels.Nodup := hT ▸ hNd
  have hSA := S.omitsOutside_of_plug_nodup P hSbase hPa
  have hSB := S.omitsOutside_of_plug_nodup P hSbase hPb
  have hSPair : ¬T.shareLeaf A B := by
    rw [hT,S.shareLeaf_plug P A B hSB]
    simp [P,scalarPairTree,CompactTree.shareLeaf,CompactTree.shareLeafForest,CompactTree.twig,A,B,hab,Ne.symm hab]
  have hLP : T.sharedLevel A B=q := by
    rw [hT,S.sharedLevel_plug P A B hPa hPb hSB]
    simp [P,scalarPairTree,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,
      CompactTree.labels,A,B,hab,Ne.symm hab]
  have hKS (z : Name O) (hz : z∈S.labels) : z∈M := by
    have hm : z∈T.labels := hT.symm ▸ ((Spine.plug_labels S P).symm ▸ mem_add.mpr (.inl hz))
    have hDis : Disjoint S.labels P.labels := by
      rw [Spine.plug_labels] at hSbase
      exact (nodup_add.mp hSbase).2.2
    have hzA : z≠A := fun he => (Multiset.disjoint_left.mp hDis hz) (he.symm ▸ hPa)
    have hzB : z≠B := fun he => (Multiset.disjoint_left.mp hDis hz) (he.symm ▸ hPb)
    rw [hl] at hm
    cases z with
    | inl z =>
      exact movingObserved_old a b z i (fun he => hzA (congrArg Sum.inl he)) (fun he => hzB (congrArg Sum.inl he))
    | inr z =>
      have hm' : mark z.1 z.2∈active (O := O) ∅ := hm
      exact False.elim (Finset.notMem_empty _ ((active_mark ∅ _ _).mp hm'))
  have hLocal (U : CompactTree (Name O)) (hUo : U.orderedForks) (hUb : Before (S.cut 0) U)
      (hUL : U.labels=(↑(marks (O := O) i) : Multiset (Name O))+P.labels)
      (hSplit : ¬U.shareLeaf x y ∧ U.sharedLevel x y=q) : H (S.plug U)=H (S.plug W) := by
    have hGlob : (S.plug U).labels=(active {i}).val := by
      apply markedTree_insert_labels T (S.plug U) hl
      rw [Spine.plug_labels,hUL,hT,Spine.plug_labels]
      ac_rfl
    have hGlobO : (S.plug U).orderedForks := S.strict_plug_replace P U 0 hSP hUo hUb
    have hLocalN : U.labels.Nodup := by
      have h := hGlob.symm ▸ (active {i}).nodup
      rw [Spine.plug_labels] at h
      exact (Multiset.nodup_add.mp h).2.1
    have hLocKeep (z : Name O) (hz : z∈U.labels) :
        z∈M ↔ z∈({x,y}:Finset (Name O)) := by
      rw [hUL,scalarPairTree_labels] at hz
      change z∈(x ::ₘ y ::ₘ 0)+(A ::ₘ B ::ₘ 0) at hz
      simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
      rcases hz with (h|h)|(h|h) <;> subst z
      · exact iff_of_true (movingObserved_mark a b i false) (Finset.mem_insert_self ..)
      · exact iff_of_true (movingObserved_mark a b i true) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine iff_of_false ?_ (by simp [A,x,y,mark])
        unfold M movingObserved
        exact fun hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 rfl
      · refine iff_of_false ?_ (by simp [B,x,y,mark])
        unfold M movingObserved
        exact fun hz => (Finset.mem_erase.mp hz).1 rfl
    have hU1 : x∈U.labels := by rw [hUL]; simp [marks,x]
    have hU2 : y∈U.labels := by rw [hUL]; simp [marks,y]
    obtain ⟨V,hV,hVL,_,hVR,_⟩ := U.trim_selected hUo hLocalN {x,y}
      (Finset.insert_nonempty _ _) (fun z hz => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hU1
        · exact hU2)
    have hV' : U.trimKeep (fun z => z∈M)=some V := by
      rw [tree_trim_congr (fun z => z∈M) (fun z => z∈({x,y}:Finset (Name O))) U hLocKeep]
      exact hV
    have hGeom := U.trim_pair_geometry (fun z=>z∈({x,y}:Finset (Name O))) V hUo
      (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (count_eq_one_of_mem hLocalN hU1) (count_eq_one_of_mem hLocalN hU2) hV
    have hVL' : V.labels=x ::ₘ y ::ₘ 0 := by simp [hVL,x,y,mark_distinct i]
    have he := V.reduced_binary hVR (mark_distinct i) hVL' (fun h => hSplit.1 (hGeom.1.mpr h))
    have hLocEq : Rearranged V W := by
      rw [← hGeom.2,hSplit.2] at he
      exact he
    have hTrim := S.trim_keep_sides P U V (hT ▸ hR) (fun z => z∈M) hKS hV'
    exact (scalarClockResponse_trim D clock ht G a b hG i _ _ hGlobO (hGlob.symm ▸ (active {i}).nodup)
      (fun z hz => hGlob.symm ▸ movingObserved_subset a b i hz) hTrim).trans
      ((scalarClockResponse_ready D clock ht G i).stable (hLocEq.spine S))
  have hCon : P.run w (S.cut 0) [x,y]
        (retainedSplitTest q x y (fun U => H (S.plug U)*F (S.plug U))) =
      P.run w (S.cut 0) [x,y]
        (retainedSplitTest q x y (fun U => H (S.plug W)*F (S.plug U))) := by
    apply P.run_congr_chronology_labels w (S.cut 0) [x,y] hP hPre
    intro U hUo hb hUL
    unfold retainedSplitTest
    split_ifs with he
    · dsimp only
      rw [hLocal U hUo hb hUL he]
    · rfl
  have hmul (U : CompactTree (Name O)) :
      retainedSplitTest q x y (fun U => H (S.plug W)*F (S.plug U)) U =
        H (S.plug W)*retainedSplitTest q x y (fun U => F (S.plug U)) U := by
    unfold retainedSplitTest
    split_ifs <;> simp
  unfold scalarLinearTie scalarLinearTieValue
  change T.run w 0 [x,y] (retainedSplitTest q x y (fun U => H U*F U)) =
    H (S.plug W)*(2*GammaPrime β μ q/β^2)
  rw [hT,Spine.run_retained_inside w q hq₁ hMass 0 S P x y (mark_distinct i) hS hxP hyP hyS,
    hCon,funext hmul,P.run_mulConst,← Spine.run_retained_inside w q hq₁ hMass 0 S P x y
      (mark_distinct i) hS hxP hyP hyS,← hT]
  rw [scalarWindow_retained_gamma_covariance_of_noAtom β hβ μ D.s hs hμ 0 l q u hq hMass
    T ho hNd hTw A B x y (Sum.inl_injective.ne hab) (hT.symm ▸ S.mem_plug P hPa)
    (hT.symm ▸ S.mem_plug P hPb) hSPair hLP (mark_distinct i) hxT hyT]

theorem scalarLinearTie_eq_value (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (l q u : ClockLevel) (hq : q∈Ioo l u) (hGap : parisiFreeMeasure μ D.s (Ioo l u)=0)
    (S : Spine (Name O)) (hS : S.excludesClock q)
    (T : CompactTree (Name O)) (hT : T=S.plug (scalarPairTree (.inl a) (.inl b) q))
    (ho : T.orderedForks) (hR : T.Reduced) (hl : T.labels=(active ∅).val)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0) :
    scalarLinearTie D clock ht G a b i μ T q = scalarLinearTieValue D clock ht G i μ S q :=
  scalarLinearTie_eq_value_of_noAtom D clock ht G a b hab hG i μ hμ l q u hq
    (measure_mono_null (singleton_subset_iff.mpr hq) hGap) S hS T hT ho hR hl hTw

end
end SKSharp.Heat.Sites
