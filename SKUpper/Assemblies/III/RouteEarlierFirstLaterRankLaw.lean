module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
import all SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route.EarlierFirstLaterRankLaw

open EarlierFirstLaterSubtree (KeptLaterSubtree kept_ancestry)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

def laterRanks (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (late : Fin (v+1)) :
    Set (AddressChoice v) :=
  {a | onAncestry T late (choiceAddress D T a).1 ∧ T.level late ≤ (choiceAddress D T a).2}

private theorem measurableSet_laterRanks (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (hk : 0 < k) (late : Fin (v+1)) :
    MeasurableSet (laterRanks D T late) := by
  have h := (addressRankMeasureLaw D v k T hk).1
  exact ((Set.to_countable {i : Fin (v+1) | onAncestry T late i}).measurableSet.preimage h.fst).inter
    (measurableSet_le measurable_const (measurable_subtype_coe.comp h.snd))

private def laterFree (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (late i : Fin (v+1)) : Set ℝ :=
  {w | T.level late ≤ freeQuantile D w ∧ legalAddress T (i,freeQuantile D w)}

private def laterContribution (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (late i : Fin (v+1)) :
    Measure (AddressChoice v) :=
  ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) • Measure.dirac (Sum.inl i : AddressChoice v) +
    ((freeRanks D.s).restrict (laterFree D T late i)).map (fun w => .inr (i,w))

private theorem restrict_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) (rows : Finset ι) (S : Set α) :
    (∑ i ∈ rows, μ i).restrict S = ∑ i ∈ rows, (μ i).restrict S := by
  classical
  induction rows using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Measure.restrict_add, ih]

private theorem laterRanks_eq_sum (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (hk : 0 < k)
    (late : Fin (v+1)) :
    (addressRankMeasure D T).restrict (laterRanks D T late) =
      ∑ i ∈ Finset.univ.filter (onAncestry T late), laterContribution D T late i := by
  classical
  let S := laterRanks D T late
  have hS : MeasurableSet S := measurableSet_laterRanks D T hk late
  let cut := {w | T.level late ≤ freeQuantile D w}
  have hQ := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hCut : MeasurableSet cut := hQ measurableSet_Ici
  unfold addressRankMeasure
  rw [restrict_finset_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  let f (w : ℝ) : AddressChoice v := .inr (i,w)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  let fiber := {w | legalAddress T (i,freeQuantile D w)}
  have hPre : f ⁻¹' S = if onAncestry T late i then cut else ∅ := by
    ext w
    by_cases h : onAncestry T late i
    · simp [f, S, laterRanks, choiceAddress, cut, h]
    · simp [f, S, laterRanks, choiceAddress, h]
  change (ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) • Measure.dirac (Sum.inl i : AddressChoice v) +
      ((freeRanks D.s).restrict fiber).map f).restrict S =
    if onAncestry T late i then laterContribution D T late i else 0
  rw [Measure.restrict_add, Measure.restrict_smul, restrict_dirac' hS,
    Measure.restrict_map hf hS, hPre]
  by_cases hi : onAncestry T late i
  · have hIn : (Sum.inl i : AddressChoice v) ∈ S := ⟨hi,ancestry_level_le hi⟩
    simp only [ite_eq_left hi, ite_eq_left hIn, Measure.restrict_restrict hCut]
    rfl
  · have hOut : (Sum.inl i : AddressChoice v) ∉ S := fun h => hi h.1
    simp only [ite_eq_right hi, ite_eq_right hOut, smul_zero, Measure.restrict_empty, Measure.map_zero, add_zero]

def keepRank {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) :
    AddressChoice H.vertices → AddressChoice B.after.vertices :=
  Sum.map B.keep.vertex (Prod.map B.keep.vertex id)

private theorem measurable_keepRank {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) :
    Measurable (keepRank B) :=
  let h := measurable_of_finite B.keep.vertex
  (measurable_inl.comp h).sumElim (measurable_inr.comp ((h.comp measurable_fst).prodMk measurable_snd))

private theorem at_tag_legal {x q p : Level} :
    q ≤ x ∧ (x = q ∨ x ∈ Ioo p q) ↔ x = q := by
  constructor
  · rintro ⟨h,h'⟩
    exact h'.resolve_right fun he => he.2.not_ge h
  · rintro rfl
    exact ⟨le_rfl,Or.inl rfl⟩

private theorem kept_laterFree_eq {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late i : Fin (H.vertices+1)} (h : KeptLaterSubtree B late)
    (hi : onAncestry H.skeleton late i) :
    laterFree D B.after.skeleton (B.keep.vertex late) (B.keep.vertex i) = laterFree D H.skeleton late i := by
  ext w
  change B.after.skeleton.level (B.keep.vertex late) ≤ freeQuantile D w ∧
    legalAddress B.after.skeleton (B.keep.vertex i,freeQuantile D w) ↔
      H.skeleton.level late ≤ freeQuantile D w ∧ legalAddress H.skeleton (i,freeQuantile D w)
  by_cases hn : i = late
  · subst i
    simp only [legalAddress, at_tag_legal, keep_level]
  · simp only [legalAddress, keep_level, h.parent i hi hn]

theorem laterRanks_map_of_keptSubtree {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late) (hk : 0 < k) :
    ((addressRankMeasure D H.skeleton).restrict (laterRanks D H.skeleton late)).map (keepRank B) =
      (addressRankMeasure D B.after.skeleton).restrict (laterRanks D B.after.skeleton (B.keep.vertex late)) := by
  classical
  let T := H.skeleton
  let U := B.after.skeleton
  let v : Fin (H.vertices+1) ↪ Fin (B.after.vertices+1) :=
    ⟨B.keep.vertex,SourceConstruction.keep_vertex_injective B.keep⟩
  let old := Finset.univ.filter (onAncestry T late)
  let new := Finset.univ.filter (onAncestry U (v late))
  have he : old.map v = new := by
    ext j
    simp only [old, new, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (kept_ancestry B late i).2 hi
    · intro hj
      obtain ⟨i,hi⟩ := h.vertices j hj
      exact ⟨i,(kept_ancestry B late i).1 (hi ▸ hj),hi⟩
  have hB : 0 < B.arity := Nat.zero_lt_of_lt B.first.isLt
  change ((addressRankMeasure D T).restrict (laterRanks D T late)).map (keepRank B) =
    (addressRankMeasure D U).restrict (laterRanks D U (v late))
  rw [laterRanks_eq_sum D T hk late, laterRanks_eq_sum D U hB (v late)]
  change (∑ i ∈ old, laterContribution D T late i).map (keepRank B) = ∑ i ∈ new, _
  rw [Measure.map_finset_sum (measurable_keepRank B).aemeasurable, ← he, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  let f (w : ℝ) : AddressChoice H.vertices := .inr (i,w)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hK := measurable_keepRank B
  have hAnc : onAncestry T late i := (Finset.mem_filter.mp hi).2
  unfold laterContribution
  have hDegree : outgoingCount U (v i) = outgoingCount T i := h.degree i hAnc
  have hLevel : U.level (v i) = T.level i := keep_level B.keep i
  have hFiber : laterFree D U (v late) (v i) = laterFree D T late i := kept_laterFree_eq h hAnc
  rw [Measure.map_add _ _ hK, Measure.map_smul _ hK.aemeasurable, Measure.map_dirac' hK,
    Measure.map_map hK hf, hDegree, hLevel, hFiber]
  rfl

theorem laterRank_integral_eq_of_keptSubtree {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late) (hk : 0 < k)
    (F : AddressChoice B.after.vertices → ℝ) :
    (∫ a in laterRanks D H.skeleton late, F (keepRank B a) ∂addressRankMeasure D H.skeleton) =
      ∫ a in laterRanks D B.after.skeleton (B.keep.vertex late),
        F a ∂addressRankMeasure D B.after.skeleton := by
  let v := B.keep.vertex
  let back := Function.invFun v
  let inv : AddressChoice B.after.vertices → AddressChoice H.vertices :=
    Sum.map back (Prod.map back id)
  have hback : Function.LeftInverse back v :=
    Function.leftInverse_invFun (SourceConstruction.keep_vertex_injective B.keep)
  have hm := measurable_of_finite back
  have hi : Measurable inv := (measurable_inl.comp hm).sumElim
    (measurable_inr.comp ((hm.comp measurable_fst).prodMk measurable_snd))
  have hinv : ∀ a, inv (keepRank B a) = a := by
    intro a
    cases a with
    | inl i => exact congrArg Sum.inl (hback i)
    | inr r => exact congrArg Sum.inr (Prod.ext (hback r.1) rfl)
  let _ := measurableEq_addressChoice B.after.vertices
  exact integral_comp_of_aeLeftInverse (measurable_keepRank B) hi
    (laterRanks_map_of_keptSubtree h hk) (.of_forall hinv) F

theorem outsideRank_not_in_laterRanks {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let T := C.strict.val.base.skeleton
    ∀ a : AddressChoice C.strict.val.base.vertices,
      outsideRankWeightV6 D T C.collapse.early C.collapse.late a ≠ 0 →
        a ∉ laterRanks D T C.collapse.late := by
  intro C T a hPay hLater
  let S : MarkedSkeleton 6 4 := T
  let b := choiceAddress D S a
  change onAncestry S 2 b.1 ∧ p ≤ b.2 at hLater
  change outsideRankWeightV6 D S 1 2 a ≠ 0 at hPay
  have hPar : S.parent = (![0,0,1,2,2,1,1] : Fin 7 → Fin 7) := rfl
  have hChildren : outsideChildrenV6 S 1 2 = {5,6} := by
    rw [outsideChildrenV6,hPar]
    decide
  have hOut (j : Fin 7) (hj : S.level j = 1) (j1 : S.parent j = 1) (jn : (2 : Fin 7) ≠ j) :
      ¬ onAncestry S j b.1 := by
    intro h
    have eq : j = b.1 := by
      by_contra hn
      have ht := ancestry_level_lt h hn
      rw [hj] at ht
      exact ht.not_ge (S.level b.1).property.2
    have h₂ : onAncestry S 2 j := eq ▸ hLater.1
    have h₁ := ancestry_to_parent h₂ jn
    rw [j1] at h₁
    exact hqp.not_ge (ancestry_level_le h₁)
  have h5 := hOut 5 rfl rfl (by decide)
  have h6 := hOut 6 rfl rfl (by decide)
  have hq' : b ≠ (1,S.level 1) := by
    intro e
    have he : b.2 = q := congrArg Prod.snd e
    exact hqp.not_ge (he ▸ hLater.2)
  apply hPay
  unfold outsideRankWeightV6
  rw [hChildren,Finset.sum_pair (by decide : (5 : Fin 7) ≠ 6)]
  simp [b,h5,h6,hq']

theorem oldFresh_oldPair_laterRank_integral_eq {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (hne : i ≠ j) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let T := A.base.skeleton
    let late := C.collapse.late
    ∀ a : AddressChoice A.base.vertices, legalChoice D T a →
      outsideRankWeightV6 D T C.collapse.early late a ≠ 0 →
    let U := A.first.oldFresh i a
    let V := A.first.oldPair i j hne
    ∀ (F : AddressChoice U.after.vertices → ℝ) (G : AddressChoice V.after.vertices → ℝ),
      (∀ᵐ b ∂(addressRankMeasure D T).restrict (laterRanks D T late), F (keepRank U b) = G (keepRank V b)) →
      (∫ b in laterRanks D U.after.skeleton (U.keep.vertex late), F b ∂addressRankMeasure D U.after.skeleton) =
        ∫ b in laterRanks D V.after.skeleton (V.keep.vertex late), G b ∂addressRankMeasure D V.after.skeleton := by
  intro C A T late a ha hPaid U V F G eq
  have hu : KeptLaterSubtree U late := EarlierFirstLaterSubtree.oldFresh_keeps_laterSubtree A.firstGeometry late
    (C.collapse.lateLevel.symm ▸ hp) i a ha (outsideRank_not_in_laterRanks realized hq hqp hp a hPaid)
  have hv : KeptLaterSubtree V late :=
    EarlierFirstLaterSubtree.oldPair_keeps_laterSubtree A.firstGeometry late i j hne
  exact (laterRank_integral_eq_of_keptSubtree hu (by decide) F).symm.trans
    ((integral_congr_ae eq).trans (laterRank_integral_eq_of_keptSubtree hv (by decide) G))

end SKUpper.Route.EarlierFirstLaterRankLaw
