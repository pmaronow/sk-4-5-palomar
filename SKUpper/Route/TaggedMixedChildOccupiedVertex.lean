module
public import SKUpper.Route.TaggedMixedChildOccupied
public import SKUpper.Route.TaggedMixedChildVertexRows
public import SKUpper.Route.TaggedMixedChildPrefixLaw
import all SKUpper.Route.TaggedMixedChildOccupied
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildPrefixLaw
import all SKUpper.Route.TaggedMixedChildVertexRows
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildCenterNative
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route
open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private taggedArmAddress_cross from SKUpper.Route.TaggedMixedChildOccupied
open private rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

private theorem unitIntegrable {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f : Z → ℝ)
    (hm : Measurable f) (hb : ∀ z, |f z| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)

private theorem childValue_tied_eq_square {D : Trial} (hρ : 0 < D.ρ)
    (s : Level) (g : Couplings 1) (x : Fin 1 → ℝ) :
    taggedMixedChildMeetValue D g s x s = taggedCutTerminalSquare D s (g,x) :=
  (taggedMixedChildMeetValue_of_le D hρ g s s le_rfl x).trans
    (taggedScalarPairFrom_tied _ _ _ _)

private theorem occupiedTerminal_meets_vertex {v k : ℕ} (T : MarkedSkeleton v k)
    (q c d : Fin (v+1)) (hc : c ∈ taggedVertexChildren T q) (hd : d ∈ taggedVertexChildren T q)
    (hcd : c ≠ d) (i : Fin k) (hi : onAncestry T c (T.terminal i)) :
    addressMeet T (T.terminal i,1) (q,T.level q) = T.level q :=
  taggedArmAddress_cross T q c d hc hd hcd _ _ (Or.inl (T.ends i).symm)
    (Or.inl rfl) (Or.inr hi) (Or.inl rfl)

theorem taggedVertexPairFour_eq_occupied {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1)
    (hc : c ∈ taggedVertexChildren H.skeleton q) (hd : d ∈ taggedVertexChildren H.skeleton q)
    (hcd : c ≠ d) (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) :
    let s := H.skeleton.level q
    taggedVertexPairFour A i j q =
      ∫ z, taggedCutTerminalSquare D s z ^ 2 ∂taggedCutPrefixLaw hρ s := by
  let T := H.skeleton
  let s := T.level q
  let V := taggedCutTerminalSquare D s
  have hV := taggedCutTerminalSquare_measurable hρ s
  have hVb z := taggedCutTerminalSquare_abs_le hρ s z
  have hV₂ : Integrable (fun z => V z ^ 2) (taggedCutPrefixLaw hρ s) :=
    unitIntegrable _ _ (hV.pow_const 2) fun z => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hVb z)
  have h₁ := occupiedTerminal_meets_vertex T q c d hc hd hcd i hi
  have h₂ := occupiedTerminal_meets_vertex T q d c hd hc hcd.symm j hj
  have h := taggedRawFour_separate_oneInEachArm hρ A hGeom i j q c d hs hc hd hcd hi hj
    (.inl q) (.inl q) trivial trivial (Or.inl rfl) (Or.inl rfl)
  dsimp only at h
  change taggedRawFour D (A.separate (.inl q) (.inl q)) i j = _ at h ⊢
  change taggedRawFour D (A.separate (.inl q) (.inl q)) i j =
    taggedArmMomentValue D s (addressMeet T (T.terminal i,1) (q,T.level q))
      (addressMeet T (T.terminal j,1) (q,T.level q)) False False at h
  rw [h₁,h₂] at h
  rw [h, taggedCutPrefixLaw_integral hρ s _ hV₂]
  unfold taggedArmMomentValue
  apply integral_congr_ae
  refine .of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
  simp only [ite_false]
  have he : taggedMixedChildMeetValue D g s x (T.level q) = V (g,x) :=
    childValue_tied_eq_square hρ s g x
  rw [he,pow_two]

theorem taggedChildVertexFour_eq_occupied {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1)
    (hc : c ∈ taggedVertexChildren H.skeleton q) (hd : d ∈ taggedVertexChildren H.skeleton q)
    (hcd : c ≠ d) (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) :
    let s := H.skeleton.level q
    taggedChildVertexFour A i j q c = ∫ z : Couplings 1 × (Fin 1 → ℝ),
      taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 *
        taggedCutTerminalSquare D s z ∂taggedCutPrefixLaw hρ s := by
  let T := H.skeleton
  let s := T.level q
  let μ := taggedCutPrefixLaw hρ s
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (taggedCutPrefixLaw hρ s))
  let ω := addressRankMeasure D T
  let _ := Marked.finite_addressRankMeasure D T
  let Z := Couplings 1 × (Fin 1 → ℝ)
  let V := taggedCutTerminalSquare D s
  let u := fun t => addressMeet T (T.terminal i,1) t
  let val := fun (z : Z) (t : Level) => taggedMixedChildMeetValue D z.1 s z.2 t
  let F := fun (l : Fin k) (z : Z) => if onAncestry T c (T.terminal l) then
    if i = l then 1 else val z (u (T.terminal l,1)) else 0
  let G := fun (a : AddressChoice H.vertices) (z : Z) =>
    if onAncestry T c (choiceAddress D T a).1 then val z (u (choiceAddress D T a)) else 0
  have hV := taggedCutTerminalSquare_measurable hρ s
  have hVb z := taggedCutTerminalSquare_abs_le hρ s z
  have hVal (t : Level) : Measurable (fun z => val z t) :=
    (taggedMixedChildMeetValue_measurable_all hρ s).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hF (l : Fin k) : Measurable (F l) := by
    by_cases hc : onAncestry T c (T.terminal l) <;> by_cases he : i = l <;>
      simp [F,hc,he,hVal,measurable_const]
  have hFm l z : |F l z| ≤ 1 := by
    by_cases hc : onAncestry T c (T.terminal l) <;> by_cases he : i = l <;>
      simp [F,hc,he,val,taggedMixedChildMeetValue_abs_le hρ]
  have hG : Measurable (Function.uncurry G) := by
    have ht : Measurable (fun a : AddressChoice H.vertices => u (choiceAddress D T a)) :=
      (Marked.FiveScore.measurable_addressMeetV4 T).comp
        (measurable_const.prodMk (measurable_choiceAddress D T))
    have hc : MeasurableSet {p : AddressChoice H.vertices × Z |
        onAncestry T c (choiceAddress D T p.1).1} :=
      measurable_fst (measurableSet_taggedRankCutPart (D := D) T q (some c))
    exact Measurable.ite hc
      ((taggedMixedChildMeetValue_measurable_all hρ s).comp
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk (ht.comp measurable_fst))))
      measurable_const
  have hGm a z : |G a z| ≤ 1 := by
    by_cases hc : onAncestry T c (choiceAddress D T a).1 <;>
      simp [G,hc,val,taggedMixedChildMeetValue_abs_le hρ]
  have prodBound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) zero_le_one
  have hFI (l : Fin k) : Integrable (fun z => F l z * V z) μ :=
    unitIntegrable μ _ ((hF l).mul hV) (fun z => prodBound (hFm l z) (hVb z))
  have hGI : Integrable (fun p : AddressChoice H.vertices × Z => G p.1 p.2 * V p.2) (ω.prod μ) :=
    unitIntegrable _ _ (hG.mul (hV.comp measurable_snd))
      (fun p => prodBound (hGm p.1 p.2) (hVb p.2))
  have hGI₀ (a : AddressChoice H.vertices) : Integrable (fun z => G a z * V z) μ := by
    have hInput : Measurable (fun z : Z => (a,z)) := measurable_const.prodMk measurable_id
    exact unitIntegrable μ _ ((hG.comp hInput).mul hV)
      (fun z => prodBound (hGm a z) (hVb z))
  have h₂ := occupiedTerminal_meets_vertex T q d c hd hc hcd.symm j hj
  have htied (g : Couplings 1) (x : Fin 1 → ℝ) :
      taggedMixedChildMeetValue D g s x (T.level q) = V (g,x) :=
    childValue_tied_eq_square hρ s g x
  have payOld (l : Fin k) : (if onAncestry T c (T.terminal l) then
      taggedRawFour D (A.oldFresh l (.inl q)) i j else 0) =
      ∫ z, F l z * V z ∂μ := by
    by_cases hl : onAncestry T c (T.terminal l)
    · rw [ite_eq_left hl, taggedCutPrefixLaw_integral hρ s _ (hFI l)]
      have h := taggedRawFour_oldFresh_oneInEachArm hρ A hGeom i j q c d hs hc hd hcd hi hj l
        (.inl q) trivial (Or.inr hl) (Or.inl rfl)
      change taggedRawFour D (A.oldFresh l (.inl q)) i j =
        taggedArmMomentValue D s (u (T.terminal l,1))
          (addressMeet T (T.terminal j,1) (q,T.level q)) (i = l) False at h
      rw [h₂] at h
      rw [h]
      simp only [taggedArmMomentValue,F,hl,ite_true,ite_false,val]
      apply integral_congr_ae
      refine .of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [htied g x]
    · simp [F,hl]
  have payNew : ∀ᵐ a ∂ω, (if onAncestry T c (choiceAddress D T a).1 then
      taggedRawFour D (A.separate a (.inl q)) i j else 0) =
      ∫ z, G a z * V z ∂μ := by
    filter_upwards [rank_ae_legal D T] with a ha
    by_cases hl : onAncestry T c (choiceAddress D T a).1
    · rw [ite_eq_left hl, taggedCutPrefixLaw_integral hρ s _ (hGI₀ a)]
      have h := taggedRawFour_separate_oneInEachArm hρ A hGeom i j q c d hs hc hd hcd hi hj a
        (.inl q) ha trivial (Or.inr hl) (Or.inl rfl)
      change taggedRawFour D (A.separate a (.inl q)) i j =
        taggedArmMomentValue D s (u (choiceAddress D T a))
          (addressMeet T (T.terminal j,1) (q,T.level q)) False False at h
      rw [h₂] at h
      rw [h]
      simp only [taggedArmMomentValue,G,hl,ite_true,ite_false,val]
      apply integral_congr_ae
      refine .of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [htied g x]
    · simp [G,hl]
  have oldSum : (∑ l : Fin k, if onAncestry T c (T.terminal l) then
      taggedRawFour D (A.oldFresh l (.inl q)) i j else 0) =
      ∫ z, (∑ l : Fin k, F l z) * V z ∂μ := by
    simp_rw [payOld,Finset.sum_mul]
    exact (integral_finsetSum _ (fun l _ => hFI l)).symm
  have rankSum : (∫ a, (if onAncestry T c (choiceAddress D T a).1 then
      taggedRawFour D (A.separate a (.inl q)) i j else 0) ∂ω) =
      ∫ z, (∫ a, G a z ∂ω) * V z ∂μ := by
    rw [integral_congr_ae payNew, integral_integral_swap hGI]
    exact integral_congr_ae (.of_forall fun z => integral_mul_const _ _)
  have hIt : Integrable (fun z => (∑ l : Fin k, F l z) * V z) μ := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun l _ => hFI l)
  have hIr : Integrable (fun z => (∫ a, G a z ∂ω) * V z) μ := by
    refine hGI.integral_prod_right.congr (.of_forall fun z => ?_)
    change (∫ a, G a z * V z ∂ω) = _
    exact integral_mul_const _ _
  have hParent : T.parent c = q :=
    ((show c ≠ 0 ∧ T.parent c = q from by simpa [taggedVertexChildren,T] using hc)).2
  have hFactor (z : Z) : (∑ l : Fin k, F l z) - (∫ a, G a z ∂ω) =
      taggedNativeRetainedChildFactor D T c i z.1 z.2 := by
    unfold taggedNativeRetainedChildFactor
    dsimp only
    rw [hParent]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      by_cases he : i = l
      · subst l
        simp [F,hi,T]
      · simp [F,val,u,s,he,Ne.symm he,addressMeet_comm T (T.terminal i,1)]
    · apply integral_congr_ae
      exact .of_forall fun a => by
        simp [G,val,u,s,addressMeet_comm T (T.terminal i,1)]
  change (∑ l : Fin k, if onAncestry T c (T.terminal l) then
      taggedRawFour D (A.oldFresh l (.inl q)) i j else 0) -
      (∫ a, (if onAncestry T c (choiceAddress D T a).1 then
        taggedRawFour D (A.separate a (.inl q)) i j else 0) ∂ω) = _
  rw [oldSum,rankSum,← integral_sub hIt hIr]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change (∑ l : Fin k, F l z) * V z - (∫ a, G a z ∂ω) * V z = _
    rw [← sub_mul,hFactor]

end SKUpper.Route
