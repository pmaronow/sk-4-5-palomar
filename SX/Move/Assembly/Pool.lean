module
public import SX.Move.Statements.Pool
public import SX.Move.Assembly.Link

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

theorem moveFourErrors_of_parts (ho : MixedOrdersStatement) (htree : MoveStrictTreeStatement)
    (hnames : MoveNamesStatement) : MoveFourErrorsStatement := by
  intro D n hn hN ht hc hm Q j A Z h x hx G hG S hS R hR a b e B V i l
  have hil : i ≠ l := (combMark_pair hS).1
  have hT := htree D j x hx
  obtain ⟨K,K',hK,_,_,he⟩ := ho D n hn hN ht hc hm _ G a b (by simp [a,b]) hG
    B x.2 hT.2.1 hT.1 (hnames j x) R hR i l hil
  refine ⟨K,K',hK,?_⟩
  unfold movePairError
  rw [h.2.2.2.2.1 x hx G]
  exact sub_eq_iff_eq_add'.mpr he

theorem movePoolAlgebra : MovePoolAlgebraStatement := by
  intro pool hp a b f
  have hb := poolAverage_const pool hp b
  unfold poolAverage at hb ⊢
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, hb, mul_left_comm]

theorem moveAverageLinear_of_parts (hl : MoveLabelsStatement) (hnames : MoveNamesStatement) :
    MoveAverageLinearStatement := by
  intro D ht n Q j x ho pool hpool G
  have he := (hl D ht n Q _ G (none,false) (none,true) (by simp)
    (jointPast x.1) x.2 ho (hnames j x)).1
  let f := fun i => linearResponseOff D ht Q G (none,false) (none,true) (jointTree x) i x.2
  change Q.alpha/2 * poolAverage pool 1 (fun S => f (combMark S)) = Q.alpha/2 * f 0
  calc
    _ = poolAverage pool 1 (fun S => Q.alpha/2 * f (combMark S)) := by
      unfold poolAverage
      rw [← Finset.mul_sum,mul_left_comm]
    _ = poolAverage pool 1 (fun _ => Q.alpha/2 * f 0) :=
      congrArg (poolAverage pool 1) (funext fun S => he (combMark S))
    _ = _ := poolAverage_const pool hpool _

theorem moveAccount_of_parts (hf : MoveFourErrorsStatement) (hp : MovePoolAlgebraStatement)
    (hm : MoveExternalStatement) : MoveAccountStatement := by
  intro D n hn hN ht hc mass Q j k pool hcard A Z h R hR
  let V := jointDomain D j (· ≤ ·) ×ˢ (univ : Set (JointTest j D.N))
  let E : MoveScalar j D.N := fun z => R z 4 - blend D * moveBottom D Z z
  have hE : ContinuousOn E V := ((continuous_apply 4).comp_continuousOn hR.1).sub
    (continuous_const.mul h.2.2.2.1).continuousOn
  refine ⟨E,hE,hm D j E hE,?_,?_⟩
  · intro x hx G hG
    refine ⟨?_,fun S hS => hf D n hn hN ht hc mass j A Z h x hx G hG S
      (Finset.mem_powersetCard.mp hS).2⟩
    dsimp only [E]
    rw [hR.2 x hx G]
    exact (hp pool hcard (Q.alpha^2/8) (blend D * moveBottom D Z (x,G))
      (moveGate D ht.1 Q x G)).symm
  · intro x hx G hG w hw
    have he := (h.2.2.2.2.2 x hx G hG w hw).2.1
    dsimp only [E]
    rw [he,mul_assoc,add_sub_cancel]

theorem moveCenteredOff_of_charge (h : MoveCenteredChargeStatement)
    (htree : MoveStrictTreeStatement) (hnames : MoveNamesStatement) : MoveCenteredOffStatement := by
  intro D n hn hN ht hc hm Q j x hx G c f
  dsimp only [f,jointOff,linearResponseOff]
  congr 1
  apply CompactTree.run_congr_support _ ∅ measure_empty _ _ _ (htree D j x hx).1.2
  intro U hu
  rw [h D n hn hN ht hc hm _ G c 0 U hu.1
    (markedTree_insert_labels (jointTree x) U (hnames j x) hu.2.2.1)]

theorem moveLinearRead_of_parts (ha : MoveAverageLinearStatement)
    (hshift : MoveCenteredOffStatement) (hd : MoveDenseStatement)
    (htree : MoveStrictTreeStatement) (hnames : MoveNamesStatement) : MoveLinearReadStatement := by
  intro D n hn hN ht hc hm Q j k pool hpool A Z hAZ R hR x hx G c
  let F := fun z => G z - c
  let f := fun y : JointTimes (j+1) => R (y,F) 1
  let g := fun y : JointTimes (j+1) => A (y,G)
  let U := jointDomain D (j+1) (· < ·)
  let V := jointDomain D (j+1) (· ≤ ·)
  have hsub : U ⊆ V := fun _ hy => ⟨hy.1.imp (fun h => le_of_lt h), hy.2⟩
  have hf : ContinuousOn f V := (continuous_apply 1).comp_continuousOn
    (hR.1.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,mem_univ _⟩))
  have hg : Continuous g := hAZ.1.comp (continuous_id.prodMk continuous_const)
  have he : EqOn f g U := by
    intro y hy
    obtain ⟨ho,hv,_⟩ := htree D _ y hy
    have hne : y.2 ∉ (jointPast y.1).map Prod.fst := by
      intro hy'
      exact lt_irrefl y.2 ((List.pairwise_append.mp (List.pairwise_cons.mp
        ((comb_order _ _ _ _ _).mp ho)).2).2.2 y.2 hy' _ (List.mem_singleton_self _))
    dsimp only [f,g]
    rw [hR.2 y hy F]
    exact (ha D ht.1 n Q _ y ho.2 pool hpool F).trans
      ((hshift D n hn hN ht hc hm _ y hy G c).trans
        (hAZ.2.2.2 y ho.2 (hnames _ y) hne hv.ne G).1.symm)
  exact he.of_subset_closure hf hg.continuousOn hsub (hd D n hn hN ht hc hm _) hx

theorem movePool_of_parts (he : OrderedTraceStatement) (hl : MoveLinkedStatement)
    (hacc : MoveAccountStatement) (hlin : MoveLinearReadStatement) : MovePoolStatement := by
  intro D n hn hN ht hc hm Q j
  obtain ⟨A,Z,h⟩ := hl D n hn hN ht hc hm j
  refine ⟨A,Z,h,?_⟩
  intro k pool hk hpool
  obtain ⟨R,hR⟩ := (he D n hn hN ht hc hm j k pool hk hpool).2.2
  obtain ⟨R',hR'⟩ := (he D n hn hN ht hc hm (j+1) k pool hk hpool).2.2
  obtain ⟨E,hE⟩ := hacc D n hn hN ht hc hm j k pool (by omega) A Z h R hR
  exact ⟨R,R',E,hR,hR',hE,hlin D n hn hN ht hc hm j k pool (by omega) A Z h.1 R' hR'⟩

end
end SKSharp
