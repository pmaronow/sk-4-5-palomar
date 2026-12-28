module
public import SKUpper.Route.Marked.SingleSeparateTwoLeafSections
public import SKUpper.Route.TaggedMixedChildJointPrefix
import all SKUpper.Route.TaggedMixedChildRank
import SKUpper.MarkedAdapters.RoundedRankGeometryV4

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route.SingleSeparateChild

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (q i : Fin (v+1))

theorem measurable_value (C : SingleSeparateChild k) :
    Measurable (C.value D T q i) := by
  cases C with
  | empty => exact measurable_const
  | one j => exact (tiedFourGradientJet_measurable D (varianceMap D (T.level q))).fst
  | two l r =>
    exact (tiedFourPairContinuation_joint_measurable D (varianceMap D (T.level q))).comp
      (measurable_const.prodMk measurable_id)

theorem norm_value_le_one (C : SingleSeparateChild k) (hd : 0 < scalarSpeed D) (x : ℝ) :
    ‖C.value D T q i x‖ ≤ 1 := by
  cases C with
  | empty => simp [value]
  | one j => exact (tiedFourGradientJet_bound D (varianceMap D (T.level q)) x).1
  | two l r => exact (tiedFourPairJet_bound D hd (varianceMap D (T.level q))
      (varianceMap D (T.level i)) x).1

private theorem measurable_scalarFieldCopy :
    Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) :=
  measurable_pi_iff.mpr fun _ => measurable_id

theorem measurable_old (C : SingleSeparateChild k) (hρ : 0 < D.ρ)
    (g : Couplings 1) (l : Fin k) :
    Measurable (fun x => C.old D T q i g x l) := by
  have hg : Measurable (scalarColumnGradient D (varianceMap D (T.level q))) :=
    (tiedFourGradientJet_measurable D (varianceMap D (T.level q))).fst
  by_cases h : onAncestry T i (T.terminal l)
  · cases C with
    | empty => simpa only [old,h,ite_true] using hg
    | two a b => simpa only [old,h,ite_true] using hg
    | one j =>
      by_cases hl : l = j
      · simp only [old,hl,ite_true,measurable_const]
      · simp only [old,hl,h,ite_false,ite_true]
        exact (taggedMixedChildMeetValue_measurable_all hρ (T.level q)).comp
          (measurable_const.prodMk (measurable_scalarFieldCopy.prodMk measurable_const))
  · cases C with
    | empty => simp only [old,h,ite_false,measurable_const]
    | two a b => simp only [old,h,ite_false,measurable_const]
    | one j =>
      by_cases hl : l = j <;> simp only [old,h,hl,ite_true,ite_false,measurable_const]

theorem measurable_old_joint (C : SingleSeparateChild k) (hρ : 0 < D.ρ)
    (g : Couplings 1) :
    Measurable (fun z : ℝ × Fin k => C.old D T q i g z.1 z.2) :=
  measurable_from_prod_countable_left (fun l => measurable_old D T q i C hρ g l)

theorem norm_old_le_one (C : SingleSeparateChild k) (hρ : 0 < D.ρ)
    (g : Couplings 1) (x : ℝ) (l : Fin k) :
    ‖C.old D T q i g x l‖ ≤ 1 := by
  have hg := (tiedFourGradientJet_bound D (varianceMap D (T.level q)) x).1
  by_cases h : onAncestry T i (T.terminal l)
  · cases C with
    | empty => simpa only [old,h,ite_true] using hg
    | two a b => simpa only [old,h,ite_true] using hg
    | one j =>
      by_cases hl : l = j
      · simp [old,hl]
      · simp only [old,hl,h,ite_false,ite_true,Real.norm_eq_abs]
        exact taggedMixedChildMeetValue_abs_le hρ g _ _ _
  · cases C with
    | empty => simp [old,h]
    | two a b => simp [old,h]
    | one j =>
      by_cases hl : l = j <;> simp [old,h,hl]

theorem taggedChild_ordered (hi : i ∈ taggedVertexChildren T q) : T.level q ≤ T.level i := by
  have h := (Finset.mem_filter.mp hi).2
  have order := (T.parentEarlier i h.1).2.le
  rwa [h.2] at order

private theorem measurable_rank_of_two_order (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (order : ∀ l r, C = .two l r → T.level q ≤ T.level i) (g : Couplings 1) :
    Measurable (fun z : ℝ × AddressChoice v => C.rank D T q i g z.1 z.2) := by
  let Z := ℝ × AddressChoice v
  let addr (z : Z) := choiceAddress D T z.2
  have haddr : Measurable addr := (measurable_choiceAddress D T).comp measurable_snd
  have gate : MeasurableSet {z : Z | onAncestry T i (addr z).1} :=
    haddr.fst (Set.to_countable {b | onAncestry T i b}).measurableSet
  cases C with
  | empty =>
    exact Measurable.ite gate
      ((tiedFourGradientJet_measurable D (varianceMap D (T.level q))).fst.comp measurable_fst)
      measurable_const
  | one j =>
    have hm : Measurable (fun z : Z => addressMeet T (addr z) (T.terminal j,1)) :=
      (Marked.FiveScore.measurable_addressMeetV4 T).comp (haddr.prodMk measurable_const)
    exact Measurable.ite gate
      ((taggedMixedChildMeetValue_measurable_all hρ (T.level q)).comp
        (measurable_const.prodMk ((measurable_scalarFieldCopy.comp measurable_fst).prodMk hm)))
      measurable_const
  | two l r =>
    exact Measurable.ite gate (measurable_tiedFourTwoLeafEndpointRead D clock T q i (order l r rfl))
      measurable_const

private theorem norm_rank_le_one_of_two_order (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (order : ∀ l r, C = .two l r → T.level q ≤ T.level i)
    (g : Couplings 1) (x : ℝ) (b : AddressChoice v) :
    ‖C.rank D T q i g x b‖ ≤ 1 := by
  by_cases h : onAncestry T i (choiceAddress D T b).1
  · cases C with
    | empty =>
      simpa only [rank,h,ite_true] using
        (tiedFourGradientJet_bound D (varianceMap D (T.level q)) x).1
    | one j =>
      simp only [rank,h,ite_true,Real.norm_eq_abs]
      exact taggedMixedChildMeetValue_abs_le hρ g _ _ _
    | two l r =>
      simpa only [rank,h,ite_true] using
        norm_tiedFourTwoLeafEndpointRead_le_one D clock T q i (order l r rfl) x b
  · cases C <;> simp [rank,h]

theorem measurable_rank (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (ordered : T.level q ≤ T.level i) (g : Couplings 1) :
    Measurable (fun z : ℝ × AddressChoice v => C.rank D T q i g z.1 z.2) :=
  measurable_rank_of_two_order D T q i C clock hρ (fun _ _ _ => ordered) g

theorem norm_rank_le_one (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (ordered : T.level q ≤ T.level i) (g : Couplings 1) (x : ℝ) (b : AddressChoice v) :
    ‖C.rank D T q i g x b‖ ≤ 1 :=
  norm_rank_le_one_of_two_order D T q i C clock hρ (fun _ _ _ => ordered) g x b

private theorem two_order_of_fits (C : SingleSeparateChild k) (fit : C.Fits T q i)
    (l r : Fin k) (eq : C = .two l r) : T.level q ≤ T.level i := by
  have hf : (SingleSeparateChild.two l r).Fits T q i := eq ▸ fit
  have h : TiedFourTwoLeafChild T q i l r := hf
  have ord := (T.parentEarlier i h.split_nonroot).2.le
  rwa [h.split_parent] at ord

theorem measurable_rank_of_fits (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (fit : C.Fits T q i) (g : Couplings 1) :
    Measurable (fun z : ℝ × AddressChoice v => C.rank D T q i g z.1 z.2) :=
  measurable_rank_of_two_order D T q i C clock hρ (two_order_of_fits T q i C fit) g

theorem norm_rank_le_one_of_fits (C : SingleSeparateChild k)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (hρ : 0 < D.ρ)
    (fit : C.Fits T q i) (g : Couplings 1) (x : ℝ) (b : AddressChoice v) :
    ‖C.rank D T q i g x b‖ ≤ 1 :=
  norm_rank_le_one_of_two_order D T q i C clock hρ (two_order_of_fits T q i C fit) g x b

end SKUpper.Route.SingleSeparateChild
