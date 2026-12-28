module
public import HeatCubicTemplateMove

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine SKSharp.Heat.Cubic Placement MarkedNames Cavity

variable {O : Type} (D : Trial) {k : ℕ}

theorem sitePairPayoff_retime_fixed (V : CompactTree (Name O)) (σ τ : Times)
    (hσ : σ 1=1) (hτ : τ 1=1) (i : ℕ)
    (hEq : σ (V.sharedLevel (mark i false) (mark i true))=τ (V.sharedLevel (mark i false) (mark i true))) :
    sitePairPayoff D (V.retimeClocks σ) i=sitePairPayoff D (V.retimeClocks τ) i := by
  funext x y
  unfold sitePairPayoff
  rw [propext (retime_shareLeaf σ _ _ V),propext (retime_shareLeaf τ _ _ V),
    retime_sharedLevel σ hσ _ _ V,retime_sharedLevel τ hτ _ _ V,hEq]

set_option maxHeartbeats 1850000 in
theorem truncatedProductMoment_panel_change (ht : 0 < D.ρ) (b : ℝ)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)} (hf : Frame V p T a c (U.concat S) B)
    (hp : p∈T.forkNodes) (hp₁ : p≠1) (hu : U.avoidsWindow ↑T.forkNodes)
    (σ τ : Times) (hσ : σ 1=1) (hτ : τ 1=1)
    (h : ∀ q∉T.forkNodes,τ q=σ q) {p' : ClockLevel} (hpp : τ p≤p')
    (ho : (V.retimeClocks τ).orderedForks)
    (ho' : (V.retimeClocks (Function.update τ p p')).orderedForks)
    (A : Labels) (G : (O → Configuration D.N) → ℝ) (E : Finset (Name O))
    (hG : ∀ u v : Name O → Configuration D.N,(∀ z∈E,u z=v z) → G (old u)=G (old v))
    (hE : ∀ z∈E,z∈T.labels ∧ z≠a ∧ z≠c)
    (hA : ∀ i∈A,mark i false∈V.labels ∧ mark i true∈V.labels)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∉T.forkNodes)
    (hOff : ∀ i∈A, τ (V.sharedLevel (mark i false) (mark i true))≠τ p ∧
      τ (V.sharedLevel (mark i false) (mark i true))≠p') :
    let W := (U.retimeClocks σ).concat (S.retimeClocks τ)
    let C (i : Fin k) := (B i).retimeClocks σ
    let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
    let left (i : ℕ) : Name O := mark i false
    let right (i : ℕ) : Name O := mark i true
    let J := usedChildren C A left right
    truncatedProductMoment D ht b G A (V.retimeClocks (Function.update τ p p'))-
      truncatedProductMoment D ht b G A (V.retimeClocks τ)=
      ∑ K ∈ J.powerset with 2≤K.card,
        forkIncrementSum D W C (armProduct D W C A left right f)
          (exteriorProduct D W C A left right f (G ∘ old)) J K (τ p) p' := by
  intro W C f left right J
  let τ' := Function.update τ p p'
  have hτ' : τ' 1=1 := (Function.update_of_ne hp₁.symm p' τ).trans hτ
  obtain ⟨hV,hV'⟩ := hf.retime_moving_pair hp hu σ τ h p'
  have hN : (W.plug (.fork (τ p) (indexedForest C))).labels.Nodup := by
    rw [← hV,CompactTree.retime_labels]
    exact hf.names
  have hW : W.ordered 0 ∧ W.cut 0≤τ p ∧ ∀ j,clockOrdered (τ p) (shapeOf (C j)).1 (shapeOf (C j)).2 :=
    physical_frame_order W (τ p) C (hV ▸ ho)
  have hW' : ∀ j,clockOrdered p' (shapeOf (C j)).1 (shapeOf (C j)).2 :=
    (physical_frame_order W p' C (hV' ▸ ho')).2.2
  have hClock (q : ClockLevel) (hq : q∈({τ p,p'} : Finset Level)) :
      clockOrdered 0 (shapeOf (W.plug (.fork q (indexedForest C)))).1
        (shapeOf (W.plug (.fork q (indexedForest C)))).2 := by
    apply forward 0 _ ∘ Deletion.from_strict
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hV ▸ ho
    · obtain rfl := Finset.mem_singleton.mp hq
      exact hV' ▸ ho'
  have hE' (z : Name O) (hz : z∈E) : z∈W.labels := by
    have hz' := hf.exterior z (hE z hz).1 (hE z hz).2.1 (hE z hz).2.2
    rw [Spine.concat_labels] at hz'
    simpa only [W,Spine.concat_labels,SKSharp.Scalar.spineRetime_labels] using hz'
  have hA' (i : ℕ) (hi : i∈A) : left i∈(W.plug (.fork (τ p) (indexedForest C))).labels ∧
      right i∈(W.plug (.fork (τ p) (indexedForest C))).labels := by
    rw [←hV,CompactTree.retime_labels]
    exact hA i hi
  have hAgree (i : ℕ) (hi : i∈A) : τ' (V.sharedLevel (left i) (right i))=τ (V.sharedLevel (left i) (right i)) :=
    Function.update_of_ne (show V.sharedLevel (left i) (right i)≠p from fun e => hFresh i hi (by rwa [e])) p' τ
  have hOff' (q : ClockLevel) (hq : q∈({τ p,p'} : Finset Level)) (i : ℕ) (hi : i∈A) :
      (W.plug (.fork q (indexedForest C))).sharedLevel (left i) (right i)≠q := by
    rcases Finset.mem_insert.mp hq with hq|hq
    · rw [hq,← hV,retime_sharedLevel τ hτ]
      exact (hOff i hi).1
    · rw [Finset.mem_singleton.mp hq,← hV',retime_sharedLevel τ' hτ',hAgree i hi]
      exact (hOff i hi).2
  have hF₀ (i : ℕ) (hi : i∈A) : sitePairPayoff D (V.retimeClocks σ) i=sitePairPayoff D (V.retimeClocks τ) i :=
    sitePairPayoff_retime_fixed D V σ τ hσ hτ i (h _ (hFresh i hi)).symm
  have hF₁ (i : ℕ) (hi : i∈A) : sitePairPayoff D (V.retimeClocks σ) i=sitePairPayoff D (V.retimeClocks τ') i :=
    sitePairPayoff_retime_fixed D V σ τ' hσ hτ' i ((hAgree i hi).trans (h _ (hFresh i hi))).symm
  have he₀ : forkPairValue D ht W (τ p) C A left right f (G ∘ old) =
      truncatedProductMoment D ht b G A (V.retimeClocks τ) := by
    unfold forkPairValue truncatedProductMoment
    rw [← hV]
    congr 1
    funext z
    apply congrArg (G (old z)*·)
    exact Finset.prod_congr rfl fun i hi => congrArg (SKUpper.clip b) ((congrFun (congrFun (hF₀ i hi) _) _).trans (sitePairPayoff_marked D _ i z))
  have he₁ : forkPairValue D ht W p' C A left right f (G ∘ old) =
      truncatedProductMoment D ht b G A (V.retimeClocks τ') := by
    unfold forkPairValue truncatedProductMoment
    rw [← hV']
    congr 1
    funext z
    apply congrArg (G (old z)*·)
    exact Finset.prod_congr rfl fun i hi => congrArg (SKUpper.clip b) ((congrFun (congrFun (hF₁ i hi) _) _).trans (sitePairPayoff_marked D _ i z))
  rw [← he₁,← he₀]
  exact forkPairValue_change D ht W hW.1 hW.2.1 hpp C hW.2.2 hW' hN hClock A left right f (G ∘ old) E hG hE' hA' hOff'

end
end SKSharp.Heat.Sites
