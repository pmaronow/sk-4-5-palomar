module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

open MeasureTheory Set
open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open SKSharp.Scalar SKSharp.Primitive SKUpper QuantitativeFollowup
open scoped Classical

private abbrev PNm (j : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)

private def pastLabels {j : ℕ} (x : SKSharp.JointTimes j) : List (PNm j) :=
  (SKSharp.jointPast x.1).flatMap fun z => [z.2.1, z.2.2]

private theorem mem_pastLabels {j : ℕ} (x : SKSharp.JointTimes j) (a : PNm j) :
    a ∈ pastLabels x ↔ ∃ i : Fin j, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold pastLabels SKSharp.jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem zero_ne_one_clock : (0 : ClockLevel) ≠ 1 := by
  intro h
  have h' := congrArg (fun q : ClockLevel => (q : ℝ)) h
  norm_num at h'

private theorem comb_fork_mem {X : Type} (x y : X) (p : ClockLevel) (b : Observations X) :
    ∀ q : ClockLevel, q ∈ (combTree x y p b).forkNodes → q = p ∨ q ∈ b.map Prod.fst := by
  induction b with
  | nil =>
    intro q hq
    simp only [comb_empty, scalarPairTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
      CompactTree.twig, Finset.mem_insert, Finset.notMem_empty, Finset.mem_union, or_false] at hq
    exact Or.inl hq
  | cons z b ih =>
    obtain ⟨s, c, d⟩ := z
    intro q hq
    have key : q = s ∨ q ∈ (combTree x y p b).forkNodes := by
      rw [comb_cons] at hq
      simpa only [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig,
        Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] using hq
    rcases key with rfl | h
    · exact Or.inr (List.mem_cons_self ..)
    · rcases ih q h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

private theorem joint_fork_mem {j : ℕ} (y : JointTimes j) (q : ClockLevel)
    (hq : q ∈ (jointTree y).forkNodes) : q = y.2 ∨ q ∈ List.ofFn y.1 := by
  unfold jointTree at hq
  rcases comb_fork_mem _ _ _ _ q hq with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [jointPast, List.map_ofFn] using h)

private theorem pastFst {j : ℕ} (x : JointTimes j) :
    (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem strict_joint {j : ℕ} (x : JointTimes j)
    (hpair : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·))
    (hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], (0 : ClockLevel) < p) :
    StrictAt 0 (jointTree x) := by
  unfold jointTree
  rw [comb_order, pastFst]
  exact List.pairwise_cons.mpr ⟨fun p hp => hpos p hp, hpair⟩

private theorem coe_append_pair {α : Type} (L : List α) (a b : α) :
    (↑L : Multiset α) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
  rw [← Multiset.coe_add]
  try rfl

private theorem joint_labels_coe {j : ℕ} (x : JointTimes j) :
    (jointTree x).labels =
      ↑(pastLabels x ++ [Sum.inl (none, false), Sum.inl (none, true)] : List (PNm j)) := by
  unfold jointTree pastLabels
  rw [comb_labels, coe_append_pair]

private theorem rootPanel_old {X : Type} (F : CompactTree X) (Ψ σ : Times)
    (h0 : (0 : ClockLevel) ∉ F.forkNodes) (hΨ : Ψ 0 = 0) {q : ClockLevel}
    (hq : q ∈ insert (0 : ClockLevel) F.forkNodes) : rootPanelAt 0 F Ψ σ q = Ψ q := by
  rcases Finset.mem_insert.mp hq with rfl | hm
  · unfold rootPanelAt
    rw [panelAt_at_free F Ψ _ h0 zero_ne_one_clock]
    simp [hΨ]
  · exact panelAt_of_mem F Ψ _ hm

private theorem mem_names_iff {β : ℝ} {r : Row β} {o : Order r} (T : Template o)
    (a : Names o) :
    a ∈ (T.L.map Prod.fst ++ (pastLabels T.y ++ [Sum.inl (none, false), Sum.inl (none, true)])) ↔
      a ∈ (active (O := JointName o.h) (marksA o)) := by
  rcases a with j | ⟨k, b⟩
  · refine iff_of_true ?_ (active_original _ _)
    obtain ⟨i, b⟩ := j
    cases i with
    | none =>
      cases b
      · exact List.mem_append_right _ (List.mem_append_right _ (by simp))
      · exact List.mem_append_right _ (List.mem_append_right _ (by simp))
    | some i =>
      exact List.mem_append_right _ (List.mem_append_left _
        ((mem_pastLabels T.y _).mpr ⟨i, by cases b <;> simp⟩))
  · have hk : (Sum.inr (k, b) : Names o) = mark (O := JointName o.h) k b := rfl
    rw [hk, active_mark]
    have hnot : mark (O := JointName o.h) k b ∉
        pastLabels T.y ++ [Sum.inl (none, false), Sum.inl (none, true)] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := (mem_pastLabels T.y _).mp h
        rcases hi with hi | hi <;> simp [mark] at hi
      · simp [mark] at h
    rw [List.mem_append, or_iff_left hnot, T.tagsL]
    unfold Cavity.tags
    simp only [marks, mark, Finset.mem_toList, List.mem_flatMap, List.mem_cons,
      Sum.inr.injEq, Prod.mk.injEq, List.not_mem_nil, or_false, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases h with h | h <;> (rw [← h.1] at ha; exact ha)
    · intro h
      exact ⟨k, h, by cases b <;> simp⟩

private theorem route_labels_eq {β : ℝ} {r : Row β} {o : Order r} (T : Template o)
    (R : RouteOn o) (hR : R ∈ routes 0 T.L T.tree) :
    R.tree.labels = (active (O := JointName o.h) (marksA o)).val := by
  have hn := T.names
  rw [route_names hR]
  rw [joint_labels_coe] at hn ⊢
  rw [Multiset.coe_add] at hn ⊢
  rw [Multiset.coe_nodup] at hn
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hn) (active _).nodup).mpr fun a => ?_
  rw [Multiset.mem_coe, Finset.mem_val]
  exact mem_names_iff T a

private theorem free_mass_bound {β : ℝ} (r : Row β) :
    ‖r.D.s‖ + (freeMeasure r.D).real univ ≤ 2 := by
  have : IsFiniteMeasure (freeMeasure r.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite r.D.profile.val r.D.s
  have hs := r.D.floorRange
  have hmass : (freeMeasure r.D).real univ = 1 - r.D.s := by
    unfold Measure.real freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [hs.2])]
  rw [hmass, Real.norm_eq_abs, abs_of_pos hs.1]
  linarith [hs.1]

private theorem panel_core {β : ℝ} {r : Row β} {o : Order r} (T : Template o) (R : RouteOn o)
    (hR : R ∈ T.activeRoutes) (hT2 : TwoSquares o) (k : ℕ)
    (hk : multBound T * cumulantBound (marksA o) ≤ price o k)
    (x : oldTimes o) (hx : strict o x) (G : test o) (hG : bounded o G) (σ : Times) :
    |T.read R x G σ| ≤ price o k * amount o * total o R σ := by
  have : IsFiniteMeasure (freeMeasure r.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite r.D.profile.val r.D.s
  have hRc : R ∈ routes 0 T.L T.tree := (List.mem_filter.mp hR).1
  have hall : allFree o R := of_decide_eq_true (List.mem_filter.mp hR).2

  have hF01 : ∀ q ∈ T.tree.forkNodes, q ∈ Ioo (0 : ClockLevel) 1 := by
    intro q hq
    rcases joint_fork_mem T.y q hq with h | h
    · exact T.good.2 q (List.mem_append_right _ (List.mem_singleton.mpr h))
    · exact T.good.2 q (List.mem_append_left _ h)
  have h0f : (0 : ClockLevel) ∉ T.tree.forkNodes := fun h => lt_irrefl _ (hF01 _ h).1
  have h1f : (1 : ClockLevel) ∉ T.tree.forkNodes := fun h => lt_irrefl _ (hF01 _ h).2
  have hτeq : ∀ q ∈ insert (0 : ClockLevel) T.tree.forkNodes,
      T.atTime x σ q = T.lift x q :=
    fun q hq => rootPanel_old T.tree (T.lift x) σ h0f (T.root x) hq
  have hτ1 : T.atTime x σ 1 = 1 := panelAt_at_top T.tree (T.lift x) _ h1f
  have hSO : SameOrder (T.lift x) (T.atTime x σ) (insert 0 T.tree.forkNodes) :=
    fun p hp q hq => by rw [hτeq p hp, hτeq q hq]
  have hroot : StrictAt (T.atTime x σ 0) (T.tree.retimeClocks (T.atTime x σ)) := by
    refine (strict_congr 0 T.tree hSO).mp ?_
    rw [T.root x, T.relabel x]
    exact strict_joint x hx.1 (fun p hp => (hx.2 p hp).1)

  have hfree : ∀ i ∈ marksA o, T.atTime x σ (R.tree.sharedLevel (mark i false) (mark i true)) =
      σ (R.tree.sharedLevel (mark i false) (mark i true)) := by
    intro i hi
    have hq := hall i hi
    have hnot := freeSlots_disjoint T.unused hRc hq
    have hne1 : R.tree.sharedLevel (mark i false) (mark i true) ≠ 1 := by
      obtain ⟨z, hz, hzq⟩ := List.mem_map.mp ((freeSlots_sub hRc).subset hq)
      have hz1 : z.2 ≠ 1 := T.top z hz
      rw [hzq] at hz1
      exact hz1
    exact rootPanelAt_free σ hnot hne1
  have htot : ∀ i ∈ marksA o,
      productReplicaPower r.D 2 (R.tree.retimeClocks (T.atTime x σ)) i =
        frozenReplicaCharge r.D R.tree σ 1 i := by
    intro i hi
    have h := frozenReplicaCharge_eq r.D R.tree σ (T.atTime x σ) hτ1 1 i (hfree i hi)
    rw [mul_one] at h
    exact h
  have hsum : ∑ i ∈ marksA o, productReplicaPower r.D 2 (R.tree.retimeClocks (T.atTime x σ)) i =
      total o R σ := Finset.sum_congr rfl htot
  have hamt : 0 ≤ amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  have hTot : 0 ≤ total o R σ := frozenReplicaTotal_nonneg r.D R.tree (marksA o) σ 1
  have hpr : 0 ≤ price o k := by unfold price; positivity
  have hmb : 0 ≤ multBound T := by unfold multBound sizeBound; positivity
  have hcb : 0 ≤ cumulantBound (marksA o) := by unfold cumulantBound; positivity
  have hpanel := panel_eq r.w (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) G (feature o)
    (marksA o)) hRc (T.atTime x σ) hroot
  unfold Template.read
  rw [hpanel]
  split_ifs with hS
  · have hU : (R.tree.retimeClocks (T.atTime x σ)).orderedForks := hS.2
    have hlabU : (R.tree.retimeClocks (T.atTime x σ)).labels =
        (active (O := JointName o.h) (marksA o)).val := by
      rw [CompactTree.retime_labels]
      exact route_labels_eq T R hRc
    have hP : |endpointProductMoment r.D r.ht.1 (SKUpper.clip o.b) G (marksA o)
        (R.tree.retimeClocks (T.atTime x σ))| ≤ amount o * total o R σ := by
      have e1 : endpointProductMoment r.D r.ht.1 (SKUpper.clip o.b) G (marksA o)
          (R.tree.retimeClocks (T.atTime x σ)) =
          truncatedProductMoment r.D r.ht.1 o.b G (marksA o) (R.tree.retimeClocks (T.atTime x σ)) := by
        rw [endpointProductMoment_ordered _ _ _ _ _ _ hU]
        rfl
      have e2 := hT2 (R.tree.retimeClocks (T.atTime x σ)) hU hlabU G hG
      rw [hsum] at e2
      rw [e1]
      exact e2
    have hA := free_mass_bound r
    have hw := route_coeff_bound (CompactWeights.ofFree_bounded r.D.s (freeMeasure r.D)) hRc
      (T.atTime x σ)
    have hK : (0 : ℝ) ≤ ((T.tree.size + 2 * T.L.length : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmono : (1 + (1 + ((T.tree.size + 2 * T.L.length : ℕ) : ℝ)) *
        (‖r.D.s‖ + (freeMeasure r.D).real univ)) ^ T.L.length ≤ multBound T := by
      unfold multBound sizeBound
      apply pow_le_pow_left₀ (by positivity)
      have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 1 + ((T.tree.size + 2 * T.L.length : ℕ) : ℝ) by positivity)
      nlinarith
    have hM : |R.multiplier r.w (T.atTime x σ)| ≤ multBound T := by
      rw [← Real.norm_eq_abs]
      exact hw.trans hmono
    have hEC : |endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) G (feature o) (marksA o)
        (R.tree.retimeClocks (T.atTime x σ))| ≤ cumulantBound (marksA o) * (amount o * total o R σ) := by
      rw [endpointCubicTest, abs_mul]
      exact mul_le_mul (abs_scalarFactor r.Q r.D.profile.val (feature o)
        (fun w => (pair_abs _ _ w).le) (marksA o) _) hP (abs_nonneg _) hcb
    rw [abs_mul]
    calc |R.multiplier r.w (T.atTime x σ)| *
          |endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) G (feature o) (marksA o)
            (R.tree.retimeClocks (T.atTime x σ))|
        ≤ multBound T * (cumulantBound (marksA o) * (amount o * total o R σ)) :=
          mul_le_mul hM hEC (abs_nonneg _) hmb
      _ = (multBound T * cumulantBound (marksA o)) * (amount o * total o R σ) := by ring
      _ ≤ price o k * (amount o * total o R σ) := mul_le_mul_of_nonneg_right hk (mul_nonneg hamt hTot)
      _ = price o k * amount o * total o R σ := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hpr hamt) hTot

public theorem PrimitivePanelValue : SKSharp.Primitive.PanelValueStatement := by
  intro β r o T R hR hT2 k hk x hx G hG σ
  unfold SKSharp.Primitive.Scale at hk
  exact panel_core T R hR hT2 k hk.1 x hx G hG σ

end SKSharp.Short.Proofs
