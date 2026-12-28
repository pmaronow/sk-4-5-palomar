module
public import SKUpper.Route.TaggedMixedChildPruning
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route
open private children child_unique through_child meet_gt commonLevels common_bdd meet_incomparable
  anc_trans from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet freshExit_pairMeet located_meet pairMeet_keep nativeMeet_comm
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

private theorem crossChildMeet {v k : ℕ} (T : MarkedSkeleton v k) (q i j : Fin (v+1))
    (hi : i ∈ taggedVertexChildren T q) (hj : j ∈ taggedVertexChildren T q) (hij : i ≠ j)
    (a b : TreeAddress v) (ha : legalAddress T a) (hb : legalAddress T b)
    (hia : onAncestry T i a.1) (hjb : onAncestry T j b.1) :
    addressMeet T a b = T.level q := by
  have hi' : i ∈ children T q := hi
  have hj' : j ∈ children T q := hj
  have hα := (through_child T ha hi' hia).1
  have hβ := (through_child T hb hj' hjb).1
  have hUpper : addressMeet T a b ≤ T.level q := le_of_not_gt fun h => by
    obtain ⟨u,hu,hua,hub⟩ := (meet_gt T q ha hb hα hβ).1 h
    exact hij ((child_unique T hi' hu hia hua).trans (child_unique T hu hj' hub hjb))
  have hAB : ¬onAncestry T a.1 b.1 :=
    fun h => hij (child_unique T hi' hj' (anc_trans T hia h) hjb)
  have hBA : ¬onAncestry T b.1 a.1 :=
    fun h => hij (child_unique T hi' hj' hia (anc_trans T hjb h))
  have hLower : T.level q ≤ addressMeet T a b := by
    change (T.level q : ℝ) ≤ (addressMeet T a b : ℝ)
    rw [meet_incomparable T a b hAB hBA]
    exact le_csSup (common_bdd T _ _) ⟨q,hα.1,hβ.1,rfl⟩
  exact le_antisymm hUpper hLower

theorem taggedSecondFourSpin_separate_correspondingChildren {D : Trial} {k : ℕ}
    {H : HistoryTree k} (hρ : 0 < D.ρ)
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j)
    (q c₀ c₁ : Fin (H.vertices+1))
    (hc₀ : c₀ ∈ taggedVertexChildren H.skeleton q)
    (hc₁ : c₁ ∈ taggedVertexChildren H.skeleton q) (hChildren : c₀ ≠ c₁)
    (hI : onAncestry H.skeleton c₀ (H.skeleton.terminal i))
    (hJ : onAncestry H.skeleton c₁ (H.skeleton.terminal j))
    (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (hB : onAncestry H.skeleton c₀ (choiceAddress D H.skeleton b).1)
    (hC : onAncestry H.skeleton c₁ (choiceAddress D H.skeleton c).1)
    (hOrder : addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) ≤
      addressMeet H.skeleton (H.skeleton.terminal j,1) (choiceAddress D H.skeleton c)) :
    let B := A.separate b c
    let s := H.skeleton.level q
    let u := addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b)
    let v := addressMeet H.skeleton (H.skeleton.terminal j,1) (choiceAddress D H.skeleton c)
    let R := responseScalarRow D
    taggedSecondFourSpin D B i j s =
      if atOriginalTag B.after (B.first,B.second) s then
        ∫ g, ∫ x, taggedScalarPairFrom R g (varianceMap D s) (varianceMap D u) x *
            taggedScalarPairFrom R g (varianceMap D s) (varianceMap D v) x
          ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R
      else 0 := by
  let B := A.separate b c
  let T := H.skeleton
  let s := T.level q
  let addr := choiceAddress D T
  let u := addressMeet T (T.terminal i,1) (addr b)
  let v := addressMeet T (T.terminal j,1) (addr c)
  have hba : legalAddress T (addr b) := by
    cases b with
    | inl _ => exact Or.inl rfl
    | inr _ => exact hb.2
  have hca : legalAddress T (addr c) := by
    cases c with
    | inl _ => exact Or.inl rfl
    | inr _ => exact hc.2
  have hi : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have hj : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have hci : c₀ ∈ children T q := hc₀
  have hcj : c₁ ∈ children T q := hc₁
  have hLower : s ≤ u :=
    ((meet_gt T q hi hba (through_child T hi hci hI).1
      (through_child T hba hci hB).1).mpr ⟨c₀,hci,hI,hB⟩).le
  obtain ⟨r, t, hr, ht, hF, hS, hD, _, _⟩ := hGeom.2.2.1 b c hb hc
  let same := sameOriginalTerminal_of_contraction
  have h02 : pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = s :=
    (pairMeet_keep same B i j).trans
      ((same H.vertices k T H.original ⟨H.contraction⟩ i j).trans
        (crossChildMeet T q c₀ c₁ hc₀ hc₁ hChildren _ _ hi hj hI hJ))
  have h01 : pairMeet B.after.original (B.keep.spin i,B.first) = u :=
    freshExit_old_pairMeet same B _ hba r hr B.first hF i
  have h23 : pairMeet B.after.original (B.keep.spin j,B.second) = v :=
    freshExit_old_pairMeet same B _ hca t ht B.second hS j
  have h03 : pairMeet B.after.original (B.keep.spin i,B.second) = s :=
    (freshExit_old_pairMeet same B _ hca t ht B.second hS i).trans
      (crossChildMeet T q c₀ c₁ hc₀ hc₁ hChildren _ _ hi hca hI hC)
  have h12 : pairMeet B.after.original (B.first,B.keep.spin j) = s :=
    (nativeMeet_comm same B.after _ _).trans
      ((freshExit_old_pairMeet same B _ hba r hr B.first hF j).trans
        (crossChildMeet T q c₁ c₀ hc₁ hc₀ (Ne.symm hChildren) _ _ hj hba hJ hB))
  have h13 : pairMeet B.after.original (B.first,B.second) = s :=
    (freshExit_pairMeet same B r t hF hS hD).trans
      ((located_meet B _ _ hba hca r t hr ht).trans
        (crossChildMeet T q c₀ c₁ hc₀ hc₁ hChildren _ _ hba hca hB hC))
  let labs : Fin 4 → Fin B.arity := ![B.keep.spin i,B.first,B.keep.spin j,B.second]
  have hInj : Function.Injective labs := by
    have hold : B.keep.spin i ≠ B.keep.spin j := fun e => hij (B.keep.spin_injective e)
    have n01 : B.keep.spin i ≠ B.first := hF.1 i
    have n03 : B.keep.spin i ≠ B.second := hS.1 i
    have n21 : B.keep.spin j ≠ B.first := hF.1 j
    have n23 : B.keep.spin j ≠ B.second := hS.1 j
    have n13 : B.first ≠ B.second := B.distinct
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp [labs, hold, Ne.symm hold, n01, Ne.symm n01, n03, Ne.symm n03,
        n21, Ne.symm n21, n23, Ne.symm n23, n13, Ne.symm n13] at h ⊢
  let e : Fin 4 ↪ Fin B.arity := ⟨labs,hInj⟩
  have hDiag (a : Fin B.arity) : pairMeet B.after.original (a,a) = 1 := by
    simp [pairMeet, meetLevel, observationCommonLevel_self, B.after.original.schedule.2.1]
  have h10 := (nativeMeet_comm same B.after B.first (B.keep.spin i)).trans h01
  have h20 := (nativeMeet_comm same B.after (B.keep.spin j) (B.keep.spin i)).trans h02
  have h30 := (nativeMeet_comm same B.after B.second (B.keep.spin i)).trans h03
  have h21 := (nativeMeet_comm same B.after (B.keep.spin j) B.first).trans h12
  have h31 := (nativeMeet_comm same B.after B.second B.first).trans h13
  have h32 := (nativeMeet_comm same B.after B.second (B.keep.spin j)).trans h23
  have hMeet (a b : Fin 4) : pairMeet B.after.original (e a,e b) =
      if a = b then 1 else if a < 2 ∧ b < 2 then u else if 2 ≤ a ∧ 2 ≤ b then v else s := by
    fin_cases a <;> fin_cases b
    · exact hDiag _
    · exact h01
    · exact h02
    · exact h03
    · exact h10
    · exact hDiag _
    · exact h12
    · exact h13
    · exact h20
    · exact h21
    · exact hDiag _
    · exact h23
    · exact h30
    · exact h31
    · exact h32
    · exact hDiag _
  have h := taggedCrossedFourSpin_of_meets D hρ B.after.original e hLower hOrder hMeet
  change taggedSecondFourSpin D B i j s = _
  unfold taggedSecondFourSpin
  split
  · exact h
  · rfl

end SKUpper.Route
