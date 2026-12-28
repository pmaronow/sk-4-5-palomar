module
public import SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route

open private crossChildMeet from SKUpper.Route.TaggedMixedChildSeparate
open private children through_child meet_vertex tag_same tagValue tagVertexWeight tagVertices
    markedAt vertexWeight oneOn atVertex originalMark anc_lt rank_ae_legal weighted_vertex_integral
    from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet freshExit_pairMeet located_meet pairMeet_keep nativeMeet_comm
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

private theorem taggedSame_atStructuralTag {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hGeom : CanonicalAppendGeometry A)
    (q : Fin (H.vertices+1)) (hs : H.skeleton.level q ∈ physicalInterior)
    (hq : originalMark H q) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b)
    (hAddr : choiceAddress D H.skeleton b = (q,H.skeleton.level q)) :
    let B := A.same b
    atOriginalTag B.after (B.first,B.second) (H.skeleton.level q) := by
  let s := H.skeleton.level q
  let B := A.same b
  have hsQ : q ∈ tagVertices H s := by
    simp only [tagVertices, Finset.mem_filter, Finset.mem_univ, true_and, markedAt]
    exact ⟨rfl,hq⟩
  have ht := tag_same hGeom hs hb
  have hw : tagVertexWeight H s (choiceAddress D H.skeleton b) = 1 := by
    unfold tagVertexWeight
    rw [hAddr, Finset.sum_eq_single q]
    · simp [vertexWeight,oneOn,atVertex]
    · intro j hj hne
      have neq : (q,H.skeleton.level q) ≠ atVertex H.skeleton j := fun e =>
        hne (congrArg Prod.fst e).symm
      simp [vertexWeight,oneOn,neq]
    · exact fun h => (h hsQ).elim
  rw [hw] at ht
  change atOriginalTag B.after (B.first,B.second) s
  by_contra hn
  have hzero : tagValue s B = 0 := ite_eq_right hn
  exact zero_ne_one (hzero.symm.trans ht)

private theorem addressMeet_comm {v k : ℕ} (T : MarkedSkeleton v k) (a b : TreeAddress v) :
    addressMeet T a b = addressMeet T b a := by
  by_cases e : a.1 = b.1
  · simp [addressMeet, e, min_comm]
  · by_cases hab : onAncestry T a.1 b.1 <;>
      by_cases hba : onAncestry T b.1 a.1
    · exact ((anc_lt T hab e).not_ge (anc_lt T hba (Ne.symm e)).le).elim
    · simp [addressMeet, e, Ne.symm e, hab, hba]
    · simp [addressMeet, e, Ne.symm e, hab, hba]
    · have he : {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)} =
          {r : ℝ | ∃ i, onAncestry T i b.1 ∧ onAncestry T i a.1 ∧ r = (T.level i : ℝ)} := by
        ext r
        constructor <;> rintro ⟨i,hi,hj,hr⟩ <;> exact ⟨i,hj,hi,hr⟩
      simp only [addressMeet,e,Ne.symm e,hab,hba,ite_false,he]

theorem taggedSecondFourSpin_commonAtMarkedVertex {D : Trial} {k : ℕ}
    {H : HistoryTree k} (hρ : 0 < D.ρ)
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j)
    (q c₀ c₁ : Fin (H.vertices+1))
    (hs : H.skeleton.level q ∈ physicalInterior)
    (hq : ∃ m, H.marks.find? (fun m => decide (m.vertex = q)) = some m ∧ m.rank = none)
    (hc₀ : c₀ ∈ taggedVertexChildren H.skeleton q)
    (hc₁ : c₁ ∈ taggedVertexChildren H.skeleton q) (hChildren : c₀ ≠ c₁)
    (hI : onAncestry H.skeleton c₀ (H.skeleton.terminal i))
    (hJ : onAncestry H.skeleton c₁ (H.skeleton.terminal j))
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hAddr : choiceAddress D H.skeleton b = (q,H.skeleton.level q)) :
    let B := A.same b
    let s := H.skeleton.level q
    let R := responseScalarRow D
    taggedSecondFourSpin D B i j s =
      ∫ g, ∫ x, taggedScalarTerminalMean R g (varianceMap D s) x ^ 4
        ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R := by
  let B := A.same b
  let T := H.skeleton
  let s := T.level q
  let a : TreeAddress H.vertices := (q,s)
  obtain ⟨r,hr,hF,hS,hD,_,_⟩ := hGeom.2.2.2.1 b hb
  have hr' : Located B a r := by
    change Located B (q,H.skeleton.level q) r
    rw [← hAddr]
    exact hr
  have ha : legalAddress T a := Or.inl rfl
  have hi : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have hj : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have hci : c₀ ∈ children T q := hc₀
  have hcj : c₁ ∈ children T q := hc₁
  have hia : addressMeet T (T.terminal i,1) a = s :=
    (addressMeet_comm T _ _).trans
      ((meet_vertex T q hi).2 (through_child T hi hci hI).1)
  have hja : addressMeet T (T.terminal j,1) a = s :=
    (addressMeet_comm T _ _).trans
      ((meet_vertex T q hj).2 (through_child T hj hcj hJ).1)
  let same := sameOriginalTerminal_of_contraction
  have h02 : pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = s :=
    (pairMeet_keep same B i j).trans
      ((same H.vertices k T H.original ⟨H.contraction⟩ i j).trans
        (crossChildMeet T q c₀ c₁ hc₀ hc₁ hChildren _ _ hi hj hI hJ))
  have h01 : pairMeet B.after.original (B.keep.spin i,B.first) = s :=
    (freshExit_old_pairMeet same B _ ha r hr' B.first hF i).trans hia
  have h23 : pairMeet B.after.original (B.keep.spin j,B.second) = s :=
    (freshExit_old_pairMeet same B _ ha r hr' B.second hS j).trans hja
  have h03 : pairMeet B.after.original (B.keep.spin i,B.second) = s :=
    (freshExit_old_pairMeet same B _ ha r hr' B.second hS i).trans hia
  have h12 : pairMeet B.after.original (B.first,B.keep.spin j) = s :=
    (nativeMeet_comm same B.after _ _).trans
      ((freshExit_old_pairMeet same B _ ha r hr' B.first hF j).trans hja)
  have h13 : pairMeet B.after.original (B.first,B.second) = s :=
    (freshExit_pairMeet same B r r hF hS hD).trans
      ((located_meet B _ _ ha ha r r hr' hr').trans (by simp [addressMeet,a]))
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
      if a = b then 1 else if a < 2 ∧ b < 2 then s else if 2 ≤ a ∧ 2 ≤ b then s else s := by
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
  have h := taggedCrossedFourSpin_of_meets D hρ B.after.original e le_rfl le_rfl hMeet
  change taggedSecondFourSpin D B i j s = _
  unfold taggedSecondFourSpin
  rw [ite_eq_left (taggedSame_atStructuralTag hGeom q hs hq b hb hAddr)]
  refine h.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => integral_congr_ae
    (Filter.Eventually.of_forall fun x => by simp only [taggedScalarPairFrom_tied]; ring)

theorem taggedSecondFourSpin_commonIntegral {D : Trial} {k : ℕ}
    {H : HistoryTree k} (hρ : 0 < D.ρ)
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j)
    (q c₀ c₁ : Fin (H.vertices+1))
    (hs : H.skeleton.level q ∈ physicalInterior)
    (hq : ∃ m, H.marks.find? (fun m => decide (m.vertex = q)) = some m ∧ m.rank = none)
    (hUnique : ∀ w, H.skeleton.level w = H.skeleton.level q →
      (∃ m, H.marks.find? (fun m => decide (m.vertex = w)) = some m ∧ m.rank = none) → w = q)
    (hc₀ : c₀ ∈ taggedVertexChildren H.skeleton q)
    (hc₁ : c₁ ∈ taggedVertexChildren H.skeleton q) (hChildren : c₀ ≠ c₁)
    (hI : onAncestry H.skeleton c₀ (H.skeleton.terminal i))
    (hJ : onAncestry H.skeleton c₁ (H.skeleton.terminal j)) :
    let s := H.skeleton.level q
    let R := responseScalarRow D
    (∫ b, cdf D (choiceAddress D H.skeleton b).2 *
      taggedSecondFourSpin D (A.same b) i j s ∂addressRankMeasure D H.skeleton) =
      (cdf D s * vertexCharge D H.skeleton q) *
        (∫ g, ∫ x, taggedScalarTerminalMean R g (varianceMap D s) x ^ 4
          ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R) := by
  let T := H.skeleton
  let s := T.level q
  let R := responseScalarRow D
  let val := ∫ g, ∫ x, taggedScalarTerminalMean R g (varianceMap D s) x ^ 4
      ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R
  have hOnly : tagVertices H s = {q} := by
    ext w
    simp only [tagVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      markedAt, Finset.mem_singleton]
    constructor
    · exact fun h => hUnique w h.1 h.2
    · rintro rfl
      exact ⟨rfl,hq⟩
  have hWeight (a : TreeAddress H.vertices) :
      tagVertexWeight H s a = vertexWeight T q a := by
    simp only [tagVertexWeight, hOnly, Finset.sum_singleton]
    rfl
  have hRead : ∀ᵐ b ∂addressRankMeasure D T, taggedSecondFourSpin D (A.same b) i j s =
      vertexWeight T q (choiceAddress D T b) * val := by
    filter_upwards [rank_ae_legal D T] with b hb
    have ht := tag_same hGeom hs hb
    rw [hWeight] at ht
    by_cases ha : choiceAddress D T b = (q,s)
    · rw [taggedSecondFourSpin_commonAtMarkedVertex hρ A hGeom i j hij q c₀ c₁
        hs hq hc₀ hc₁ hChildren hI hJ b hb ha]
      have hw : vertexWeight T q (choiceAddress D T b) = 1 := by
        unfold vertexWeight oneOn
        rw [Set.indicator_of_mem]
        exact Set.mem_singleton_iff.mpr ha
      rw [hw, one_mul]
    · have hw : vertexWeight T q (choiceAddress D T b) = 0 := by
        unfold vertexWeight oneOn
        exact Set.indicator_of_notMem (fun h => ha (Set.mem_singleton_iff.mp h)) _
      rw [hw] at ht ⊢
      have hNo : ¬ atOriginalTag (A.same b).after ((A.same b).first,(A.same b).second) s := by
        intro ht'
        have hOne : tagValue s (A.same b) = 1 := ite_eq_left ht'
        exact one_ne_zero (hOne.symm.trans ht)
      simp [taggedSecondFourSpin, hNo]
  change (∫ b, cdf D (choiceAddress D T b).2 *
      taggedSecondFourSpin D (A.same b) i j s ∂addressRankMeasure D T) = _ * val
  calc
    _ = ∫ b, (cdf D (choiceAddress D T b).2 *
        vertexWeight T q (choiceAddress D T b)) * val ∂addressRankMeasure D T := by
      apply integral_congr_ae
      filter_upwards [hRead] with b he
      rw [he, mul_assoc]
    _ = _ := by
      rw [integral_mul_const, weighted_vertex_integral D H (vertexCharge_nonneg D T) q]

end SKUpper.Route
