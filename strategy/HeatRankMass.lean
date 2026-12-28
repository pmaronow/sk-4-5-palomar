module
public import HeatRankGrid
public import HeatChoiceEnvelope

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

open ChoiceChart

variable {X : Type}

mutual
  theorem sharedLevel_one_or_node (x y : X) (T : CompactTree X) :
      T.sharedLevel x y=1 ∨ T.sharedLevel x y∈T.forkNodes := by
    cases T with
    | leaf => exact .inl rfl
    | fork q P =>
      have h := sharedLevelForest_fallback_or_node x y q P
      rcases h with h|h|h
      · exact .inl h
      · right
        change sharedLevelForest x y q P∈insert q (forestForkNodes P)
        rw [h]
        exact Finset.mem_insert_self ..
      · exact .inr (Finset.mem_insert_of_mem h)
  termination_by structural T

  theorem sharedLevelForest_fallback_or_node (x y : X) (q : ClockLevel) (P : CompactForest X) :
      sharedLevelForest x y q P=1 ∨ sharedLevelForest x y q P=q ∨
        sharedLevelForest x y q P∈forestForkNodes P := by
    cases P with
    | nil => exact .inr (.inl rfl)
    | cons T P =>
      unfold sharedLevelForest
      split
      · exact (sharedLevel_one_or_node x y T).imp_right fun h => .inr (Finset.mem_union_left _ h)
      · exact (sharedLevelForest_fallback_or_node x y q P).imp_right fun h =>
          h.imp_right fun h => Finset.mem_union_right _ h
  termination_by structural P
end

theorem runPositive_nonneg (v : CompactWeights) (hw : ∀ q,v.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (hf : ∀ U,0≤ f U) : 0≤ runPositive v a l T f := by
  induction l generalizing T with
  | nil => exact hf T
  | cons x l ih =>
    rw [runPositive,← choiceCharts_sum]
    apply List.sum_nonneg
    intro z hz
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hD,hR⟩ := choiceCharts_supported v x a T ho hL C hC
    have hW := choiceCharts_goodWeights v hw x a T hL C hC
    cases C with
    | atom c U => exact mul_nonneg hW.1 (ih U hR.ordered hR.occupied)
    | edge s F =>
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem hD fun q hq => ih (F q) (hR q hq).ordered (hR q hq).occupied)

def forkPotential (g : ClockLevel → ℝ) (b : ℝ) (T : CompactTree X) : ℝ := b+∑ z ∈ T.forkNodes,g z

theorem forkPotential_nonneg {g : ClockLevel → ℝ} (hg : ∀ z, 0≤ g z) {b : ℝ} (hb : 0≤ b) (T : CompactTree X) :
    0 ≤ forkPotential g b T :=
  add_nonneg hb (Finset.sum_nonneg fun z _ => hg z)

lemma ChoiceResult.forkPotential_le {x : X} {a : ClockLevel} {T U : CompactTree X} {q : Option ClockLevel}
    (H : ChoiceResult x a T q U) {g : ClockLevel → ℝ} (hg : ∀ z,0≤ g z) (b : ℝ) :
    forkPotential g b U≤ forkPotential g b T+q.elim 0 g := by
  unfold forkPotential
  refine (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg H.levels (fun z _ _ => hg z)) b).trans ?_
  cases q with
  | none => simp only [addedLevels,Finset.union_empty,Option.elim,add_zero,le_rfl]
  | some q =>
    simp only [addedLevels,Finset.union_singleton,Option.elim]
    by_cases h : q∈T.forkNodes
    · rw [Finset.insert_eq_of_mem h]
      exact le_add_of_nonneg_right (hg q)
    · rw [Finset.sum_insert h]
      linarith

set_option maxHeartbeats 1000000 in

theorem runPositive_forkPotential_price (v : CompactWeights) [IsFiniteMeasure v.free]
    (hm : v.free.real univ≤1) (hw : ∀ q,v.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (g : ClockLevel → ℝ) (hG : ∀ q,0 ≤ g q) (hGi : Integrable g v.free)
    {b : ℝ} (hb : 0≤ b) (f : CompactTree X → ℝ) (hf : ∀ U,0≤ f U) (hP : ∀ U,f U≤ forkPotential g b U) :
    runPositive v a l T f≤(4*(s:ℝ)^2)^l.length*(forkPotential g b T+l.length*(∫ q,g q ∂v.free)) := by
  let M := ∫ q,g q ∂v.free
  have hM : 0≤ M := integral_nonneg hG
  let R := 4*(s:ℝ)^2
  have hR : 0≤ R := by unfold R; positivity
  induction l generalizing T with
  | nil => simpa only [runPositive,List.length_nil,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul] using hP T
  | cons x l ih =>
    let X (U : CompactTree _) := if U.orderedForks ∧ U.occupied then runPositive v a l U f else 0
    have hX (U : CompactTree _) : 0≤ X U := by
      unfold X
      split
      · next h => exact runPositive_nonneg v hw a l U h.1 h.2 f hf
      · exact le_rfl
    have hEq : choosePositive v x a T (fun U => runPositive v a l U f)=choosePositive v x a T X := by
      rw [← choiceCharts_sum,← choiceCharts_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro C hC
      obtain ⟨hd,hc⟩ := choiceCharts_supported v x a T ho hL C hC
      refine C.apply_congr v.free hd ?_
      cases C with
      | atom c U => exact (ite_eq_left ⟨hc.ordered,hc.occupied⟩).symm
      | edge d U => intro q hq; exact (ite_eq_left ⟨(hc q hq).ordered,(hc q hq).occupied⟩).symm
    let A := forkPotential g b T + l.length*M
    let E (q : Option ClockLevel) := R^l.length*(A+q.elim 0 g)
    have hA : 0≤ A := add_nonneg (forkPotential_nonneg hG hb T) (by positivity)
    have hElim (q : Option ClockLevel) : 0≤ q.elim 0 g := by cases q <;> first | exact le_rfl | exact hG _
    have hE (q : Option ClockLevel) : 0≤ E q :=
      mul_nonneg (pow_nonneg hR _) (add_nonneg hA (hElim q))
    have hI : Integrable (fun q => E (some q)) v.free := ((integrable_const A).add hGi).const_mul _
    have hPrice := choosePositive_price v hw x a T ho hL X hX E hE hI ?_
    · change choosePositive v x a T (fun U => runPositive v a l U f) ≤ _
      rw [hEq]
      refine hPrice.trans ?_
      have hStep : (T.size:ℝ) ≤ s := by exact_mod_cast (show T.size ≤ s from le_trans (Nat.le_add_right _ _) hs)
      have he : price v.free E=R^l.length*(A+v.free.real univ*A+M) := by
        unfold price E
        simp only [Option.elim,add_zero]
        rw [integral_const_mul,integral_add (integrable_const A) hGi,integral_const,smul_eq_mul]
        unfold M
        ring
      have hHalf : A+v.free.real univ*A+M≤2*(A+M) := by
        have h := mul_le_mul_of_nonneg_right hm hA
        linarith
      have hP₂ : price v.free E≤ R^l.length*(2*(A+M)) := he.le.trans
        (mul_le_mul_of_nonneg_left hHalf (pow_nonneg hR _))
      have hFac : 2*(T.size:ℝ)^2≤2*(s:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hStep _) (by norm_num)
      refine (mul_le_mul hFac hP₂ (price_nonneg v.free hE) (by positivity)).trans_eq ?_
      rw [List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
      unfold A R
      ring
    · intro q U hU
      unfold X
      rw [ite_eq_left ⟨hU.ordered,hU.occupied⟩]
      have hUs : U.size+2*l.length ≤ s := by have := hU.size; simp only [List.length_cons] at hs; omega
      refine (ih U hU.ordered hU.occupied hUs).trans ?_
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
      have h := hU.forkPotential_le hG b
      unfold A
      linarith only [h]

end
end SKSharp.Heat.CompactTree
