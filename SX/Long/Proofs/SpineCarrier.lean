module
public import SX.Long.Statements.SpineRoutes

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank SKSharp.Path Thermal Scalar
open Paper FRSB Cavity SKRow.Schedule

set_option maxHeartbeats 1000000

private lemma stamp_eq_iff {i j : Fin 6} :
    SKSharp.Long.Spine.stamp i = SKSharp.Long.Spine.stamp j ↔ i = j := by
  constructor
  · intro h
    have h1 : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have h2 : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  · rintro rfl
    rfl

private lemma stamp_ne_zero (j : Fin 6) : SKSharp.Long.Spine.stamp j ≠ 0 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < ((j.val : ℝ) + 1) / 8 := by positivity
  linarith

private lemma stamp1_ne0 : SKSharp.Long.Spine.stamp 1 ≠ SKSharp.Long.Spine.stamp 0 :=
  fun e => absurd (stamp_eq_iff.mp e) (by decide)

private lemma place_zero (q t : Level) : SKSharp.Long.Spine.place q t 0 = 0 := by
  simp [SKSharp.Long.Spine.place, (stamp_ne_zero 0).symm, (stamp_ne_zero 1).symm]

private lemma place_one (q t : Level) : SKSharp.Long.Spine.place q t 1 = 1 := by
  have h0 : (1 : Level) ≠ SKSharp.Long.Spine.stamp 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [SKSharp.Long.Spine.stamp] at this
  have h1 : (1 : Level) ≠ SKSharp.Long.Spine.stamp 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [SKSharp.Long.Spine.stamp] at this
  simp [SKSharp.Long.Spine.place, h0, h1]

private lemma place_s0 (q t : Level) :
    SKSharp.Long.Spine.place q t (SKSharp.Long.Spine.stamp 0) = q := by
  simp [SKSharp.Long.Spine.place]

private lemma place_s1 (q t : Level) :
    SKSharp.Long.Spine.place q t (SKSharp.Long.Spine.stamp 1) = t := by
  simp [SKSharp.Long.Spine.place, stamp1_ne0]

private theorem retime_comb {X : Type} (g : ClockLevel → ClockLevel)
    (x y : X) (p : ClockLevel) (B : Observations X) :
    (combTree x y p B).retimeClocks g = combTree x y (g p) (B.map fun v => (g v.1, v.2)) := by
  induction B with
  | nil => rfl
  | cons v B ih =>
    obtain ⟨q, a, b⟩ := v
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig, ih]

private lemma initial_retime (τ : Times) :
    SKSharp.Long.Spine.initial.retimeClocks τ =
      jointTree ((fun _ : Fin 1 => τ (SKSharp.Long.Spine.stamp 0)), τ (SKSharp.Long.Spine.stamp 1)) := by
  unfold SKSharp.Long.Spine.initial jointTree
  rw [retime_comb]
  congr 1

private lemma joint_strict (q t : Level) (hq : 0 < q) (hqt : q < t) :
    StrictAt 0 (jointTree ((fun _ : Fin 1 => q), t)) := by
  unfold jointTree
  apply (comb_order _ _ (jointPast (fun _ : Fin 1 => q)) 0 t).mpr
  have hpw : List.Pairwise (· < ·) ([0, q, t] : List Level) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hq
      · exact hq.trans hqt
    · refine List.pairwise_cons.mpr ⟨?_, by simp⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      exact hqt
  simpa [jointPast] using hpw

private lemma joint_labels (q t : Level) :
    (jointTree ((fun _ : Fin 1 => q), t)).labels =
      (active (O := SKSharp.Long.Spine.O) ∅).val := by
  unfold jointTree
  rw [comb_labels]
  apply (Multiset.Nodup.ext ?_ (active _).nodup).mpr
  · intro x
    rw [← Finset.mem_def]
    rcases x with ⟨a, c⟩ | ⟨i, c⟩
    · simp only [active_original, iff_true]
      rcases a with _ | j
      · cases c <;> simp [jointPast]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        cases c <;> simp [jointPast]
    · simp [jointPast, active, mark]
  · simp [jointPast]
    decide

private lemma initial_forkNodes (x : ClockLevel) (hx : x ∈ (SKSharp.Long.Spine.initial).forkNodes) :
    x = SKSharp.Long.Spine.stamp 0 ∨ x = SKSharp.Long.Spine.stamp 1 := by
  simp only [SKSharp.Long.Spine.initial, SKSharp.jointTree, SKSharp.jointPast,
    SKSharp.Heat.Placement.combTree, SKSharp.Heat.Placement.comb,
    Spine.pairChart, SKSharp.Scalar.scalarPairTree, Spine.plug,
    SKSharp.Heat.CompactTree.forkNodes, SKSharp.Heat.CompactTree.forestForkNodes,
    SKSharp.Heat.CompactForest.append, SKSharp.Heat.CompactTree.twig, List.ofFn_succ,
    List.ofFn_zero, Finset.mem_insert, Finset.union_empty, Finset.empty_union] at hx
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

private lemma initial_s1 : SKSharp.Long.Spine.stamp 1 ∈ (SKSharp.Long.Spine.initial).forkNodes := by
  simp [SKSharp.Long.Spine.initial, SKSharp.jointTree, SKSharp.jointPast,
    SKSharp.Heat.Placement.combTree, SKSharp.Heat.Placement.comb,
    Spine.pairChart, SKSharp.Scalar.scalarPairTree, Spine.plug,
    SKSharp.Heat.CompactTree.forkNodes, SKSharp.Heat.CompactTree.forestForkNodes,
    SKSharp.Heat.CompactForest.append, SKSharp.Heat.CompactTree.twig]

private lemma unused_initial :
    Unused (0 : ClockLevel) SKSharp.Long.Spine.initial SKSharp.Long.Spine.insertions := by
  refine ⟨by simp [SKSharp.Long.Spine.insertions, stamp_eq_iff], fun x hx => ?_⟩
  simp only [SKSharp.Long.Spine.insertions, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨stamp_ne_zero _, fun hf => ?_⟩ <;>
    rcases initial_forkNodes _ hf with h | h <;>
    exact absurd (stamp_eq_iff.mp h) (by decide)

private lemma not_free (r : Route (SKSharp.Long.Spine.N))
    (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) (x : Level)
    (hx : x = 0 ∨ x = SKSharp.Long.Spine.stamp 0 ∨ x = SKSharp.Long.Spine.stamp 1) :
    x ∉ r.freeSlots := by
  intro h
  have hs := (freeSlots_sub hr).subset h
  rcases hx with rfl | rfl | rfl <;>
    simp [SKSharp.Long.Spine.insertions, stamp_eq_iff, (stamp_ne_zero _).symm] at hs

noncomputable section

private instance freeMeasureFinite' (d : SKSharp.Long.Row) : IsFiniteMeasure (freeMeasure d.D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s

private instance freeFinite' (d : SKSharp.Long.Row) :
    IsFiniteMeasure (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free :=
  inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))

private lemma freeAtomless (d : SKSharp.Long.Row) (p : Level) : freeMeasure d.D {p} = 0 :=
  SKSharp.actualFree_atomless d.geo.clock d.geo.mass p

private lemma ccpc_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (σ τ : Configuration D.N) :
    |centeredPairClipAt D H q σ τ| ≤ 2 * H := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hMean : |clipMeanAt D H q| ≤ H := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact pairClipAt_abs_le D hH q z)).trans_eq (by rw [probReal_univ, mul_one])
  unfold centeredPairClipAt
  exact (abs_sub _ _).trans ((add_le_add (clip_abs_bound hH) hMean).trans_eq (by ring))

private lemma G_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (z : LongList) :
    ∀ w, ‖(args d.D d.H z).2 w‖ ≤ 2 * d.H := fun w => by
  rw [Real.norm_eq_abs]
  exact ccpc_bound d.D hH z.2 _ _

private lemma slots_congr (ν : Measure Level) (F G : Times → ℝ) (s : List Level) (σ : Times)
    (h : ∀ τ : Times, (∀ x, x ∉ s → τ x = σ x) → F τ = G τ) :
    integrateSlots ν F s σ = integrateSlots ν G s σ := by
  induction s generalizing σ with
  | nil => exact h σ (fun _ _ => rfl)
  | cons u us ih =>
    simp only [integrateSlots]
    congr 1
    funext r
    apply ih
    intro τ hτ
    apply h
    intro x hx
    rw [hτ x (fun hm => hx (List.mem_cons_of_mem _ hm))]
    exact Function.update_of_ne (fun e => hx (by rw [e]; exact List.mem_cons_self)) _ _

private lemma slots_zero (ν : Measure Level) (s : List Level) (σ : Times) :
    integrateSlots ν (fun _ => 0) s σ = 0 := by
  induction s generalizing σ with
  | nil => rfl
  | cons u us ih => simp [integrateSlots, ih]

private lemma sum_filter {α : Type} (l : List α) (p : α → Prop) (f : α → ℝ) :
    ((l.filter (fun r => decide (p r))).map f).sum = (l.map fun r => if p r then f r else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih]

private lemma restore_forward (U : SKSharp.Long.Spine.Tree) : (Rearranged.restore id 0 U).forward 0 := by
  have h := Rearranged.restore_realize id 0 (shapeOf U).1 (shapeOf U).2
  rw [realize_shapeOf, mapClocks_id] at h
  rw [h]
  unfold CompactTree.forward
  rw [shapeOf_realize]
  exact clip_ordered 0 _ _

private def Psi (d : SKSharp.Long.Row) (G : (SKSharp.Long.Spine.O → Configuration d.D.N) → ℝ)
    (A : Labels) (U : SKSharp.Long.Spine.Tree) : ℝ :=
  projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 U *
    productMoment d.D d.ht.1 G A (Rearranged.restore id 0 U)

private lemma Psi_meas (d : SKSharp.Long.Row) (G : (SKSharp.Long.Spine.O → Configuration d.D.N) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C) (A : Labels) (c : ℝ) :
    TreeTestMeasurable (fun _ : Unit => fun U => c * Psi d G A U) := fun P => by
  let _ := clockBorel P
  have hE : ∀ q : clocks P, productMoment d.D d.ht.1 G A (Rearranged.restore id 0 (CompactShape.realize P q)) =
      clippedProductMoment d.D d.ht.1 d.D.profile.val G A (CompactShape.realize P (CompactShape.clip 0 P q)) := by
    intro q
    rw [← clippedProductMoment_eq d.D d.ht.1 G A _ (restore_forward _)]
    rw [Rearranged.restore_realize, mapClocks_id]
  have hM : Measurable (fun q : clocks P =>
      clippedProductMoment d.D d.ht.1 d.D.profile.val G A (CompactShape.realize P (CompactShape.clip 0 P q))) :=
    ((clippedProductMoment_admissible d.D d.ht.1 d.D.profile.val G hC hG A).meas P).comp
      ((continuous_clip P).comp (continuous_const.prodMk continuous_id)).measurable
  have hS : Measurable (fun q : clocks P =>
      projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 (CompactShape.realize P q)) :=
    (projectedScalarFactor_cont d.D d.hc _ _ 0 1 P).measurable
  have : Measurable (fun q : clocks P => c * Psi d G A (CompactShape.realize P q)) := by
    unfold Psi
    simp only [hE]
    exact measurable_const.mul (hS.mul hM)
  exact this.comp measurable_snd

private lemma Psi_bound (d : SKSharp.Long.Row) (G : (SKSharp.Long.Spine.O → Configuration d.D.N) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C) (A : Labels) (c : ℝ) (U : SKSharp.Long.Spine.Tree) :
    ‖c * Psi d G A U‖ ≤ ‖c‖ * (6 * (C * 2 ^ A.card)) := by
  unfold Psi
  rw [← clippedProductMoment_eq d.D d.ht.1 G A _ (restore_forward _), norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (projectedScalarFactor_bound _ _ _ _ _ _)
    (clippedProductMoment_bound _ _ _ _ hC hG _ _) (norm_nonneg _) (by norm_num)) (norm_nonneg _)

private def labelsOf (b : SKSharp.Long.Spine.Mode) : Labels := if b then {0, 1} else {0}

private lemma zero_mem_labelsOf (b : SKSharp.Long.Spine.Mode) : 0 ∈ labelsOf b := by
  cases b <;> simp [labelsOf]

private lemma left_ne_right : SKSharp.Long.Spine.left ≠ SKSharp.Long.Spine.right := by
  simp [SKSharp.Long.Spine.left, SKSharp.Long.Spine.right]

private lemma support_labels (q t : Level) (U : SKSharp.Long.Spine.Tree)
    (hU : U.labels = ((marks (O := SKSharp.Long.Spine.O) 0 ++ marks (O := SKSharp.Long.Spine.O) 1 :
      List SKSharp.Long.Spine.N) : Multiset SKSharp.Long.Spine.N) +
      (jointTree ((fun _ : Fin 1 => q), t)).labels) :
    U.labels = (active (O := SKSharp.Long.Spine.O) {0, 1}).val := by
  let T := jointTree ((fun _ : Fin 1 => q), t)
  have hL : T.labels = (active (O := SKSharp.Long.Spine.O) ∅).val := joint_labels q t
  let V : SKSharp.Long.Spine.Tree :=
    .leaf ((↑(marks (O := SKSharp.Long.Spine.O) 0) : Multiset SKSharp.Long.Spine.N) + T.labels)
  have hV := markedTree_insert_labels T V hL rfl
  exact markedTree_insert_second_labels V U (by decide) hV (by
    rw [hU]
    change ((Multiset.ofList (marks (O := SKSharp.Long.Spine.O) 0 ++ marks (O := SKSharp.Long.Spine.O) 1)) +
      T.labels) = (↑(marks (O := SKSharp.Long.Spine.O) 1) : Multiset SKSharp.Long.Spine.N) +
        ((↑(marks (O := SKSharp.Long.Spine.O) 0) : Multiset SKSharp.Long.Spine.N) + T.labels)
    rw [show (Multiset.ofList (marks (O := SKSharp.Long.Spine.O) 0 ++ marks (O := SKSharp.Long.Spine.O) 1)) =
      (↑(marks (O := SKSharp.Long.Spine.O) 0) : Multiset SKSharp.Long.Spine.N) +
        (↑(marks (O := SKSharp.Long.Spine.O) 1) : Multiset SKSharp.Long.Spine.N) from rfl]
    ac_rfl)

private lemma canonical_true (d : SKSharp.Long.Row) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) :
    SKSharp.Long.Spine.canonical d true z t = SKSharp.Long.Spine.coef d true *
      (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
        (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
          mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 (labelsOf true) U) := by
  have hS := joint_strict z.2 t hz0 hzt
  change d.Q.alpha^2/4 * (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
      (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
        (scalarFactor d.Q d.D.profile.val (pair SKSharp.Long.Spine.left SKSharp.Long.Spine.right) {0, 1} U *
          productMoment d.D d.ht.1 (args d.D d.H z).2 {0, 1} U)) = _
  congr 1
  apply CompactTree.run_congr_support _ ∅ measure_empty 0 _ _ hS.2
  intro U hU
  have hUL := support_labels z.2 t U hU.2.2.1
  rw [mixedRowCharge, projectedScalarFactor_actual d.D d.hm d.size d.ht d.hc _ _ left_ne_right 0 1
    (by decide) U hU.1 hUL, clippedProductMoment_eq d.D d.ht.1 _ _ U (forward 0 U (Deletion.from_strict hU.1))]
  rfl

private lemma canonical_false (d : SKSharp.Long.Row) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) :
    SKSharp.Long.Spine.canonical d false z t = SKSharp.Long.Spine.coef d false *
      (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
        (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
          mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 (labelsOf false) U) := by
  have hS := joint_strict z.2 t hz0 hzt
  have hL := joint_labels z.2 t
  change d.Q.alpha/2 * linearResponseSecond d.D d.ht.1 d.Q (args d.D d.H z).2 SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right (combTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right) t
      (jointPast (fun _ : Fin 1 => z.2))) 0 1 t = _
  have key : linearResponseSecond d.D d.ht.1 d.Q (args d.D d.H z).2 SKSharp.Long.Spine.left
      SKSharp.Long.Spine.right (combTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right) t
        (jointPast (fun _ : Fin 1 => z.2))) 0 1 t =
      scalarSpeed d.D/2 * (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
        (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
          mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 {0} U) :=
    linearResponseSecond_stampedRun d.D d.hm d.size d.ht d.hc _ _ _ left_ne_right 0 1 (by decide)
      (combTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right) t
        (jointPast (fun _ : Fin 1 => z.2))) hS.2 hL t
  rw [key]
  have hR : d.Q.scalarRate = scalarSpeed d.D :=
    Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have e : SKSharp.Long.Spine.coef d false = d.Q.alpha/2 * (scalarSpeed d.D/2) := by
    simp only [SKSharp.Long.Spine.coef, Bool.false_eq_true, ite_false, hR]
    ring
  rw [e, mul_assoc]
  rfl

private lemma canonical_eq (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) :
    SKSharp.Long.Spine.canonical d b z t = SKSharp.Long.Spine.coef d b *
      (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
        (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
          mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 (labelsOf b) U) := by
  cases b
  · exact canonical_false d z t hz0 hzt
  · exact canonical_true d z t hz0 hzt

private lemma stamp_lt_one (j : Fin 6) : SKSharp.Long.Spine.stamp j < 1 := by
  change ((j.val : ℝ) + 1) / 8 < 1
  have h : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
  linarith

private lemma run_stamped (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d) (z : LongList) (t : Level)
    (hzt : z.2 < t) (ht1 : t < 1) (A : Labels) :
    (jointTree ((fun _ : Fin 1 => z.2), t)).run (.ofFree d.D.s (freeMeasure d.D)) 0
        (marks 0 ++ marks 1) (fun U => clockGateProduct (hardClockGate t) (mixedSplitGates 0 1) U *
          mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 A U) =
      stampedRun (.ofFree d.D.s (freeMeasure d.D)) 0 SKSharp.Long.Spine.insertions
        SKSharp.Long.Spine.initial (SKSharp.Long.Spine.place z.2 t) (SKSharp.Long.Spine.stamp 1)
        (mixedSplitGates 0 1) (mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 A) := by
  have hH : 0 ≤ d.H := hd.pos.1.le
  have hF := mixedRowCharge_admissible d.D d.hc d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right 0 1 A (by positivity : (0:ℝ) ≤ 2 * d.H) (G_bound d hH z)
  obtain ⟨B, hB, hFb⟩ := hF.bdd
  have hW := ofFree_continuous d.D.s (fun p => freeAtomless d p)
  have h1 : (1 : Level) ∉ SKSharp.Long.Spine.insertions.map Prod.snd := by
    simp only [SKSharp.Long.Spine.insertions, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (h | h | h | h) <;> exact absurd h.symm (stamp_lt_one _).ne
  have hUnique : ∀ q ∈ insert 1 SKSharp.Long.Spine.initial.forkNodes, q ≠ SKSharp.Long.Spine.stamp 1 →
      SKSharp.Long.Spine.place z.2 t q ≠ SKSharp.Long.Spine.place z.2 t (SKSharp.Long.Spine.stamp 1) := by
    intro q hq hne
    rw [place_s1]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [place_one]
      exact ht1.ne'
    · rcases initial_forkNodes q hq with rfl | rfl
      · rw [place_s0]
        exact hzt.ne
      · exact absurd rfl hne
  have hAt := run_eq_stamped (.ofFree d.D.s (freeMeasure d.D)) (fun p => freeAtomless d p)
    (CompactWeights.ofFree_bounded d.D.s (freeMeasure d.D)) hW.1.measurable hW.2.measurable
    0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial unused_initial
    (SKSharp.Long.Spine.place z.2 t) (place_one _ _) (SKSharp.Long.Spine.stamp 1) initial_s1 h1
    hUnique (mixedSplitGates 0 1) _ hF.scalar_treeMeasurable B hB hFb
  rw [initial_retime, place_s0, place_s1, place_zero] at hAt
  exact hAt

private lemma panel_point (d : SKSharp.Long.Row) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) (A : Labels) (hA : 0 ∈ A) (R : SKSharp.Long.Spine.Rte)
    (hR : R ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) (τ : Times)
    (hτ : ∀ x, x ∉ R.freeSlots → τ x = SKSharp.Long.Spine.place z.2 t x) :
    R.panel (.ofFree d.D.s (freeMeasure d.D)) (mixedRowCharge d.D d.ht.1 (args d.D d.H z).2
        SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 A) τ =
      R.panel (.ofFree d.D.s (freeMeasure d.D)) (Psi d (args d.D d.H z).2 A) τ ∧
    (R.tree.shareLeaf (mark 0 false) (mark 0 true) →
      R.panel (.ofFree d.D.s (freeMeasure d.D)) (mixedRowCharge d.D d.ht.1 (args d.D d.H z).2
        SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 A) τ = 0) := by
  have h0 : τ 0 = 0 := (hτ 0 (not_free R hR 0 (Or.inl rfl))).trans (place_zero _ _)
  have hs0 : τ (SKSharp.Long.Spine.stamp 0) = z.2 :=
    (hτ _ (not_free R hR _ (Or.inr (Or.inl rfl)))).trans (place_s0 _ _)
  have hs1 : τ (SKSharp.Long.Spine.stamp 1) = t :=
    (hτ _ (not_free R hR _ (Or.inr (Or.inr rfl)))).trans (place_s1 _ _)
  unfold Route.panel
  by_cases ha : R.allowed τ
  · have hbase : StrictAt (τ 0) (SKSharp.Long.Spine.initial.retimeClocks τ) := by
      rw [initial_retime, hs0, hs1, h0]
      exact joint_strict _ _ hz0 hzt
    have hS := (order_route τ hR).mpr ⟨hbase, ha⟩
    rw [h0] at hS
    have hf : (R.tree.retimeClocks τ).forward 0 := forward 0 _ (Deletion.from_strict hS.2)
    have hres : Rearranged.restore id 0 (R.tree.retimeClocks τ) = R.tree.retimeClocks τ := by
      rw [Rearranged.restore_ordered id 0 _ hf, (R.tree.retimeClocks τ).retime_eq_of_fixed id (fun _ _ => rfl)]
    constructor
    · simp only [mixedRowCharge, Psi, hres, clippedProductMoment_eq d.D d.ht.1 _ A _ hf]
    · intro hsh
      have hsU : (R.tree.retimeClocks τ).shareLeaf (mark 0 false) (mark 0 true) := by
        rw [CompactTree.retime_shareLeaf]
        exact hsh
      have hz : productMoment d.D d.ht.1 (args d.D d.H z).2 A (R.tree.retimeClocks τ) = 0 := by
        unfold productMoment
        have hzero : (fun w => (args d.D d.H z).2 (old w) *
            ∏ i ∈ A, markedFluctuation d.D i (R.tree.retimeClocks τ) w) = fun _ => 0 := by
          funext w
          rw [Finset.prod_eq_zero hA (by simp [markedFluctuation, hsU]), mul_zero]
        rw [hzero]
        simp [CompactTree.namedEval]
      simp only [mixedRowCharge, clippedProductMoment_eq d.D d.ht.1 _ A _ hf, hz, mul_zero]
  · rw [R.factor_eq, ite_eq_right ha]
    simp

private lemma gate_cases (T : SKSharp.Long.Spine.Tree) :
    clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) (mixedSplitGates 0 1) T = 0 ∨
    clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) (mixedSplitGates 0 1) T = 1 := by
  simp only [clockGateProduct, mixedSplitGates, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, clockGateFactor, hardClockGate]
  split_ifs <;> norm_num

private lemma route_term (d : SKSharp.Long.Row) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) (A : Labels) (hA : 0 ∈ A) (R : SKSharp.Long.Spine.Rte)
    (hR : R ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
    clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) (mixedSplitGates 0 1) R.tree *
      integrateSlots (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free
        (R.panel (.ofFree d.D.s (freeMeasure d.D)) (mixedRowCharge d.D d.ht.1 (args d.D d.H z).2
          SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 A)) R.freeSlots
        (SKSharp.Long.Spine.place z.2 t) =
    if SKSharp.Long.Spine.live R then
      integrateSlots (freeMeasure d.D) (R.panel (.ofFree d.D.s (freeMeasure d.D))
        (Psi d (args d.D d.H z).2 A)) R.freeSlots (SKSharp.Long.Spine.place z.2 t) else 0 := by
  have hIJ := slots_congr (freeMeasure d.D) _ _ R.freeSlots (SKSharp.Long.Spine.place z.2 t)
    (fun τ hτ => (panel_point d z t hz0 hzt A hA R hR τ hτ).1)
  change clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) (mixedSplitGates 0 1) R.tree *
      integrateSlots (freeMeasure d.D) _ R.freeSlots _ = _
  rcases gate_cases R.tree with hg | hg
  · have hl : ¬ SKSharp.Long.Spine.live R := fun hl => by
      have h2 := hl.2
      rw [hg] at h2
      norm_num at h2
    rw [hg, zero_mul, ite_eq_right hl]
  · by_cases hsh : R.tree.shareLeaf (mark 0 false) (mark 0 true)
    · have hl : ¬ SKSharp.Long.Spine.live R := fun hl => hl.1 hsh
      rw [ite_eq_right hl, hg, one_mul]
      rw [slots_congr (freeMeasure d.D) _ (fun _ => 0) R.freeSlots (SKSharp.Long.Spine.place z.2 t)
        (fun τ hτ => (panel_point d z t hz0 hzt A hA R hR τ hτ).2 hsh), slots_zero]
    · have hl : SKSharp.Long.Spine.live R := ⟨hsh, hg⟩
      rw [ite_eq_left hl, hg, one_mul, hIJ]

private lemma stamped_sum (d : SKSharp.Long.Row) (z : LongList) (t : Level)
    (hz0 : 0 < z.2) (hzt : z.2 < t) (A : Labels) (hA : 0 ∈ A) :
    stampedRun (.ofFree d.D.s (freeMeasure d.D)) 0 SKSharp.Long.Spine.insertions
        SKSharp.Long.Spine.initial (SKSharp.Long.Spine.place z.2 t) (SKSharp.Long.Spine.stamp 1)
        (mixedSplitGates 0 1) (mixedRowCharge d.D d.ht.1 (args d.D d.H z).2 SKSharp.Long.Spine.left
            SKSharp.Long.Spine.right 0 1 A) =
      (SKSharp.Long.Spine.panels.map fun r => integrateSlots (freeMeasure d.D)
        (r.panel (.ofFree d.D.s (freeMeasure d.D)) (Psi d (args d.D d.H z).2 A)) r.freeSlots
          (SKSharp.Long.Spine.place z.2 t)).sum := by
  unfold stampedRun SKSharp.Long.Spine.panels
  rw [sum_filter]
  congr 1
  apply List.map_congr_left
  intro R hR
  exact route_term d z t hz0 hzt A hA R hR

private lemma piece_eq (hProd : SKSharp.Long.Spine.ProductStatement) (d : SKSharp.Long.Row)
    (hd : SKSharp.Long.Spine.Data d) (b : SKSharp.Long.Spine.Mode) (h : ℝ) (z : LongList)
    (r : SKSharp.Long.Spine.Rte) (hr : r ∈ SKSharp.Long.Spine.panels) :
    SKSharp.Long.Spine.piece d b h r .actual z = SKSharp.Long.Spine.coef d b *
      integrateSlots (freeMeasure d.D) (r.panel (.ofFree d.D.s (freeMeasure d.D))
        (Psi d (args d.D d.H z).2 (labelsOf b))) r.freeSlots
          (SKSharp.Long.Spine.place z.2 (SKSharp.Long.Spine.clockAt d b h z)) := by
  have hH : 0 ≤ d.H := hd.pos.1.le
  have hr0 : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial :=
    (List.mem_filter.mp hr).1
  let c := SKSharp.Long.Spine.coef d b
  have hF : (fun τ => SKSharp.Long.Spine.scalar d b r τ *
      SKSharp.Long.Spine.raw d b z (r.tree.retimeClocks τ)) =
      r.panel (.ofFree d.D.s (freeMeasure d.D)) (fun U => c * Psi d (args d.D d.H z).2 (labelsOf b) U) := by
    funext τ
    simp only [SKSharp.Long.Spine.scalar, SKSharp.Long.Spine.raw, Route.panel, Psi, labelsOf, c]
    ring
  have hReg : Placement.Regular (fun τ => SKSharp.Long.Spine.scalar d b r τ *
      SKSharp.Long.Spine.raw d b z (r.tree.retimeClocks τ)) := by
    rw [hF]
    exact Route.regular_panel (CompactWeights.ofFree_bounded d.D.s (freeMeasure d.D))
      (CompactWeights.ofFree_left_measurable d.D.s (freeMeasure d.D))
      (CompactWeights.ofFree_right_measurable d.D.s (freeMeasure d.D))
      (Psi_meas d _ (by positivity : (0:ℝ) ≤ 2 * d.H) (G_bound d hH z) _ c)
      (by positivity) (Psi_bound d _ (by positivity : (0:ℝ) ≤ 2 * d.H) (G_bound d hH z) _ c) hr0
  have key := (hProd d b h z r hr _ hReg).2.2
  change integrateSlots (freeMeasure d.D) _ r.freeSlots
    (SKSharp.Long.Spine.place z.2 (SKSharp.Long.Spine.clockAt d b h z)) =
    SKSharp.Long.Spine.piece d b h r .actual z at key
  rw [← key, hF]
  have hfac := integrateSlots_factor (freeMeasure d.D) r.freeSlots (fun _ => c)
    (r.panel (.ofFree d.D.s (freeMeasure d.D)) (Psi d (args d.D d.H z).2 (labelsOf b)))
    (fun _ _ _ _ => rfl) (SKSharp.Long.Spine.place z.2 (SKSharp.Long.Spine.clockAt d b h z))
  rw [← hfac]
  congr 1
  funext τ
  simp only [Route.panel]
  ring

private lemma main (hProd : SKSharp.Long.Spine.ProductStatement) (d : SKSharp.Long.Row)
    (hd : SKSharp.Long.Spine.Data d) (b : SKSharp.Long.Spine.Mode) (h : ℝ) (z : LongList)
    (hz0 : 0 < z.2) (hlo : z.2 < SKSharp.Long.Spine.clockAt d b h z)
    (hhi : SKSharp.Long.Spine.clockAt d b h z < 1) :
    SKSharp.Long.Spine.canonical d b z (SKSharp.Long.Spine.clockAt d b h z) =
      SKSharp.Long.Spine.total d b h .actual z := by
  rw [canonical_eq d b z _ hz0 hlo, run_stamped d hd z _ hlo hhi,
    stamped_sum d z _ hz0 hlo _ (zero_mem_labelsOf b), ← List.sum_map_mul_left]
  unfold SKSharp.Long.Spine.total
  congr 1
  apply List.map_congr_left
  intro r hr
  exact (piece_eq hProd d hd b h z r hr).symm

end

public theorem SpineCarrier : SKSharp.Long.Spine.CarrierStatement := by
  intro hProd _ d hd b h _ z hz hlo hhi
  exact main hProd d hd b h z hz.1.1 hlo hhi

end SKSharp.Long.Proofs
