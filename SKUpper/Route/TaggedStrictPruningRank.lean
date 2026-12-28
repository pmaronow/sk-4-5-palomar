module
public import SKUpper.Route.TaggedStrictPruningMasks
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
public import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
import all SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open FourPapersCommon MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route.TaggedStrictPruning

open EarlierFirstLaterRankLaw
  (laterRanks laterFree laterContribution laterRanks_eq_sum at_tag_legal measurableSet_laterRanks)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure ForkConeEquiv {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l)
    (p : Fin (H.vertices + 1)) (q : Fin (J.vertices + 1)) where
  vertex : {i // onAncestry H.skeleton p i} ≃ {j // onAncestry J.skeleton q j}
  spin : {i // onAncestry H.skeleton p (H.skeleton.terminal i)} ≃
    {j // onAncestry J.skeleton q (J.skeleton.terminal j)}
  root : (vertex ⟨p, Subdivision.ancestry_refl H.skeleton p⟩).val = q
  level : ∀ i, J.skeleton.level (vertex i).val = H.skeleton.level i.val
  parentLevel : ∀ i, i.val ≠ p →
    J.skeleton.level (J.skeleton.parent (vertex i).val) =
      H.skeleton.level (H.skeleton.parent i.val)
  degree : ∀ i, outgoingCount J.skeleton (vertex i).val = outgoingCount H.skeleton i.val

namespace ForkConeEquiv

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  {p : Fin (H.vertices + 1)} {q : Fin (J.vertices + 1)}

def vertexMap (e : ForkConeEquiv H J p q) (i : Fin (H.vertices+1)) : Fin (J.vertices+1) :=
  if hi : onAncestry H.skeleton p i then (e.vertex ⟨i,hi⟩).val else q

def vertexBack (e : ForkConeEquiv H J p q) (j : Fin (J.vertices+1)) : Fin (H.vertices+1) :=
  if hj : onAncestry J.skeleton q j then (e.vertex.symm ⟨j,hj⟩).val else p

private theorem cone_root_eq (e : ForkConeEquiv H J p q) :
    J.skeleton.level q = H.skeleton.level p := by
  have h := e.level ⟨p,Subdivision.ancestry_refl H.skeleton p⟩
  rw [e.root] at h
  exact h

private theorem liveFree_eq (e : ForkConeEquiv H J p q) (D : Trial)
    (i : {v // onAncestry H.skeleton p v}) :
    laterFree D J.skeleton q (e.vertex i).val = laterFree D H.skeleton p i.val := by
  ext w
  change J.skeleton.level q ≤ freeQuantile D w ∧
      legalAddress J.skeleton ((e.vertex i).val,freeQuantile D w) ↔
    H.skeleton.level p ≤ freeQuantile D w ∧ legalAddress H.skeleton (i.val,freeQuantile D w)
  by_cases hi : i.val = p
  · have he : i = ⟨p,Subdivision.ancestry_refl H.skeleton p⟩ := Subtype.ext hi
    subst i
    simp only [e.root, legalAddress, at_tag_legal, e.cone_root_eq]
  · simp only [legalAddress,e.cone_root_eq,e.level,e.parentLevel i hi]

def rank (e : ForkConeEquiv H J p q) : AddressChoice H.vertices → AddressChoice J.vertices :=
  Sum.map e.vertexMap (Prod.map e.vertexMap id)

private def rankBack (e : ForkConeEquiv H J p q) : AddressChoice J.vertices → AddressChoice H.vertices :=
  Sum.map e.vertexBack (Prod.map e.vertexBack id)

private theorem measurable_rank (e : ForkConeEquiv H J p q) : Measurable e.rank :=
  let hm := measurable_of_finite e.vertexMap
  (measurable_inl.comp hm).sumElim (measurable_inr.comp ((hm.comp measurable_fst).prodMk measurable_snd))

private theorem measurable_rankBack (e : ForkConeEquiv H J p q) : Measurable e.rankBack :=
  let hm := measurable_of_finite e.vertexBack
  (measurable_inl.comp hm).sumElim (measurable_inr.comp ((hm.comp measurable_fst).prodMk measurable_snd))

private theorem vertexBack_vertexMap (e : ForkConeEquiv H J p q)
    {i : Fin (H.vertices + 1)} (hi : onAncestry H.skeleton p i) :
    e.vertexBack (e.vertexMap i) = i := by
  simp only [vertexMap,dite_eq_left hi]
  unfold vertexBack
  rw [dite_eq_left (e.vertex ⟨i,hi⟩).property]
  exact congrArg Subtype.val (e.vertex.symm_apply_apply ⟨i,hi⟩)

theorem choiceLevel_rank (e : ForkConeEquiv H J p q) (D : Trial) (a : AddressChoice H.vertices)
    (ha : a ∈ laterRanks D H.skeleton p) :
    (choiceAddress D J.skeleton (e.rank a)).2 = (choiceAddress D H.skeleton a).2 := by
  cases a with
  | inl i =>
    have hi : onAncestry H.skeleton p i := ha.1
    change J.skeleton.level (e.vertexMap i) = H.skeleton.level i
    simpa only [vertexMap,dite_eq_left hi] using e.level ⟨i,hi⟩
  | inr r => rfl

theorem rank_legal_and_later (e : ForkConeEquiv H J p q) (D : Trial)
    (a : AddressChoice H.vertices) (ha : a ∈ laterRanks D H.skeleton p)
    (h : legalChoice D H.skeleton a) :
    legalChoice D J.skeleton (e.rank a) ∧ e.rank a ∈ laterRanks D J.skeleton q := by
  have hLevel := e.choiceLevel_rank D a ha
  cases a with
  | inl i =>
    have hi : onAncestry H.skeleton p i := ha.1
    refine ⟨trivial,?_,?_⟩
    · change onAncestry J.skeleton q (e.vertexMap i)
      simp only [vertexMap,dite_eq_left hi]
      exact (e.vertex ⟨i,hi⟩).property
    · rw [hLevel,e.cone_root_eq]
      exact ha.2
  | inr r =>
    rcases r with ⟨i,w⟩
    have hi : onAncestry H.skeleton p i := ha.1
    have hFree : w ∈ laterFree D H.skeleton p i := ⟨ha.2,h.2⟩
    have hTar : w ∈ laterFree D J.skeleton q (e.vertex ⟨i,hi⟩).val :=
      (e.liveFree_eq D ⟨i,hi⟩).symm ▸ hFree
    change (w ∈ Ioo 0 (1-D.s) ∧ legalAddress J.skeleton (e.vertexMap i,freeQuantile D w)) ∧
      (onAncestry J.skeleton q (e.vertexMap i) ∧ J.skeleton.level q ≤ freeQuantile D w)
    simp only [vertexMap,dite_eq_left hi]
    exact ⟨⟨h.1,hTar.2⟩,⟨(e.vertex ⟨i,hi⟩).property,hTar.1⟩⟩

private theorem rankBack_rank (e : ForkConeEquiv H J p q) (D : Trial)
    (a : AddressChoice H.vertices) (ha : a ∈ laterRanks D H.skeleton p) :
    e.rankBack (e.rank a) = a := by
  cases a with
  | inl i => exact congrArg Sum.inl (e.vertexBack_vertexMap ha.1)
  | inr r => exact congrArg Sum.inr (Prod.ext (e.vertexBack_vertexMap ha.1) rfl)

theorem map_rankMeasure (e : ForkConeEquiv H J p q) (D : Trial)
    (hk : 0 < k) (hl : 0 < l) :
    ((addressRankMeasure D H.skeleton).restrict (laterRanks D H.skeleton p)).map e.rank =
      (addressRankMeasure D J.skeleton).restrict (laterRanks D J.skeleton q) := by
  classical
  rw [laterRanks_eq_sum D H.skeleton hk, laterRanks_eq_sum D J.skeleton hl,
    Measure.map_finset_sum e.measurable_rank.aemeasurable]
  let V := {i // onAncestry H.skeleton p i}
  let W := {j // onAncestry J.skeleton q j}
  have hV (F : Fin (H.vertices+1) → Measure (AddressChoice J.vertices)) :
      (∑ i ∈ Finset.univ.filter (onAncestry H.skeleton p), F i) = ∑ i : V, F i.val := by
    exact (Finset.sum_subtype (p := onAncestry H.skeleton p) (Finset.univ.filter (onAncestry H.skeleton p)) (fun i => by simp) F)
  have hW (F : Fin (J.vertices+1) → Measure (AddressChoice J.vertices)) :
      (∑ j ∈ Finset.univ.filter (onAncestry J.skeleton q), F j) = ∑ j : W, F j.val := by
    exact (Finset.sum_subtype (p := onAncestry J.skeleton q) (Finset.univ.filter (onAncestry J.skeleton q)) (fun j => by simp) F)
  rw [hV,hW,← e.vertex.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (⟨i.val,i.property⟩ : V) = i := Subtype.ext rfl
  let f : ℝ → AddressChoice H.vertices := fun w => .inr (i.val,w)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hrank := e.measurable_rank
  unfold laterContribution
  rw [Measure.map_add _ _ hrank, Measure.map_smul _ hrank.aemeasurable,
    Measure.map_dirac' hrank, Measure.map_map hrank hf,
    e.degree,e.level,e.liveFree_eq]
  have hf' : e.rank ∘ f = fun w => .inr ((e.vertex i).val,w) := by
    funext w
    change Sum.inr (e.vertexMap i.val,w) = _
    simp only [vertexMap,dite_eq_left i.property,hi]
  rw [hf']
  simp only [rank,vertexMap,dite_eq_left i.property,Sum.map_inl,hi]

theorem integral_comp_rank (e : ForkConeEquiv H J p q) (D : Trial)
    (hk : 0 < k) (hl : 0 < l) (F : AddressChoice J.vertices → ℝ) :
    (∫ a in laterRanks D H.skeleton p, F (e.rank a) ∂addressRankMeasure D H.skeleton) =
      ∫ b in laterRanks D J.skeleton q, F b ∂addressRankMeasure D J.skeleton := by
  have hS := measurableSet_laterRanks D H.skeleton hk p
  let _ := measurableEq_addressChoice J.vertices
  exact integral_comp_of_aeLeftInverse e.measurable_rank e.measurable_rankBack
    (e.map_rankMeasure D hk hl)
    ((ae_restrict_mem hS).mono fun a ha => e.rankBack_rank D a ha) F

end ForkConeEquiv
end SKUpper.Route.TaggedStrictPruning
