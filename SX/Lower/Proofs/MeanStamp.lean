module
public import SX.Lower.Statements.MeanOff
public import ShortMixedStampedLinear
public import HeatCubicSlotFubini
public import LowerReplicaMoments
public import HeatTwoPanelResidualPoint
public import HeatTwoMovementMeas
public import PlacementStrictMeasure
public import HeatShiftPanelClip
public import HeatCubicIntegratedBudget
public import PlacementMultiplicity

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.CompactTree SKSharp.LowerFork
open scoped Classical BigOperators ENNReal

noncomputable section

private theorem mean_jointPast_fst {j : ℕ} (u : Fin j → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  all_goals rfl

private theorem mean_retime_comb {X : Type} (g : ClockLevel → ClockLevel) (x y : X)
    (p : ClockLevel) (b : Observations X) :
    (combTree x y p b).retimeClocks g =
      combTree x y (g p) (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig, ih]

private theorem mean_joint_retime {j : ℕ} (y x : JointTimes j) (σ : Times)
    (h₂ : σ y.2 = x.2) (h₁ : ∀ i, σ (y.1 i) = x.1 i) :
    (jointTree y).retimeClocks σ = jointTree x := by
  unfold jointTree
  rw [mean_retime_comb, h₂]
  congr 1
  unfold jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp, h₁ i]

private theorem mean_strict_of_domain {D : Trial} {j : ℕ} (x : JointTimes j)
    (h : x ∈ jointDomain D j (· < ·)) : StrictAt 0 (jointTree x) := by
  obtain ⟨hpw, hmem⟩ := h
  have hlist : (jointPast x.1).map Prod.fst ++ [x.2] = List.ofFn x.1 ++ [x.2] := by
    rw [mean_jointPast_fst]
  unfold jointTree
  rw [comb_order, hlist]
  refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hpw⟩
  exact (hmem c hc).1.1

private theorem mean_base_fork_iff {i j : ℕ} (B : MeanPanel i j) (q : ClockLevel) :
    q ∈ B.base.forkNodes ↔ q = B.p := by
  unfold MeanPanel.base
  rw [comb_forks]
  simp

private theorem mean_atTime_pivot {i j : ℕ} (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ B.p = p := by
  unfold MeanPanel.atTime rootPanelAt
  exact panelAt_of_mem B.base (fun _ => p) (Function.update σ 0 0)
    ((mean_base_fork_iff B B.p).mpr rfl)

private theorem mean_atTime_zero {i j : ℕ} (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ 0 = 0 := by
  have h0 : (0 : ClockLevel) ∉ B.base.forkNodes := B.comb.root
  unfold MeanPanel.atTime rootPanelAt
  rw [panelAt_of_nmem B.base (fun _ => p) (Function.update σ 0 0) h0]
  simp

private theorem mean_atTime_one {i j : ℕ} (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ 1 = 1 := by
  have h1 : (1 : ClockLevel) ∉ B.base.forkNodes := B.comb.top
  unfold MeanPanel.atTime rootPanelAt
  rw [panelAt_of_nmem B.base (fun _ => p) (Function.update σ 0 0) h1]
  simp

private theorem mean_base_retime {i j : ℕ} (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.base.retimeClocks (B.atTime p σ) = jointTree (Fin.elim0, p) := by
  let y : JointTimes 0 := (Fin.elim0, B.p)
  have hy : B.base = jointTree y := by
    rfl
  rw [hy]
  exact mean_joint_retime y (Fin.elim0, p) (B.atTime p σ)
    (mean_atTime_pivot B p σ) (by intro k; exact Fin.elim0 k)

private theorem mean_domain {P : Parameters} (X : Sample P) (hC : X.Charts)
    (x : ℝ) (hx : x ∈ X.region) :
    X.times [] false x ∈ jointDomain X.D 0 (· < ·) := by
  have hdepth : depth [] ≤ X.d := by simp [depth]
  exact hC.strict [] hdepth false x hx

private theorem mean_assigned {P : Parameters} {i j : ℕ} (X : Sample P)
    (hC : X.Charts) (B : MeanPanel i j) (x : ℝ) (hx : x ∈ X.region) :
    Assigned (O := JointName 0) ((none, false) : JointName 0) ((none, true) : JointName 0)
      B.p 0 [] (B.atTime (X.mark [] false x) id) := by
  have hd := mean_domain X hC x hx
  have hs : StrictAt 0 (jointTree (X.times [] false x)) := mean_strict_of_domain _ hd
  have hp : X.mark [] false x < 1 := by
    change (X.times [] false x).2 < 1
    obtain ⟨_, hmem⟩ := hd
    exact (hmem (X.times [] false x).2 (by simp)).1.2
  have heq : B.base.retimeClocks (B.atTime (X.mark [] false x) id) =
      jointTree (X.times [] false x) := by
    rw [mean_base_retime]
    apply congrArg jointTree
    apply Prod.ext
    · funext k
      exact Fin.elim0 k
    · rfl
  refine ⟨mean_atTime_zero B _ id, mean_atTime_one B _ id, ?_, ?_⟩
  · simpa only [mean_atTime_pivot] using hp
  · change StrictAt 0 (B.base.retimeClocks (B.atTime (X.mark [] false x) id))
    rw [heq]
    exact hs

private theorem mean_term_eq_panel {P : Parameters} {i j : ℕ} (X : Sample P)
    (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (p : Level) (hbase : StrictAt 0 (jointTree (Fin.elim0, p))) (σ : Times) :
    B.term X R p σ = R.panel (CompactWeights.ofFree X.D.s (freeMeasure X.D))
      (pairTest X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
        (fun _ => 1) i j) (B.atTime p σ) := by
  let w := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  have hroot : StrictAt ((B.atTime p σ) 0) (B.base.retimeClocks (B.atTime p σ)) := by
    rw [mean_atTime_zero, mean_base_retime]
    exact hbase
  have hp := panel_eq w
    (pairTest X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
      (fun _ => 1) i j) hR (B.atTime p σ) hroot
  by_cases hv : B.valid R p σ
  · have hvS : StrictAt 0 (R.tree.retimeClocks (B.atTime p σ)) := by
      simpa only [MeanPanel.valid] using hv
    simp only [MeanPanel.term, hv]
    rw [hp]
    simp only [mean_atTime_zero, hvS, pairTest, endpointCubicTest,
      endpointProductMoment_ordered X.D X.ht.1 id (fun _ => (1 : ℝ)) {i, j}
        (R.tree.retimeClocks (B.atTime p σ)) hvS.2,
      MeanPanel.moment, panelCoefficient, productMoment, id_eq]
    simp
    ring
  · have hnot : ¬ StrictAt 0 (R.tree.retimeClocks (B.atTime p σ)) := by
      simpa only [MeanPanel.valid] using hv
    simp only [MeanPanel.term, hv]
    rw [hp]
    simp only [mean_atTime_zero, hnot]
    simp

private theorem mean_map_if_filter {α : Type} (l : List α) (q : α → Prop)
    [DecidablePred q] (f : α → ℝ) :
    (l.map fun x => if q x then f x else 0).sum =
      ((l.filter fun x => decide (q x)).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : q x <;> simp [h, ih]

private theorem mean_pairRoute_integral {P : Parameters} {i j : ℕ} (X : Sample P)
    (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (p : Level) (hbase : StrictAt 0 (jointTree (Fin.elim0, p))) :
    pairRoute X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
        (fun _ => 1) i j R (B.atTime p id) =
      integrateSlots (freeMeasure X.D) (fun σ => B.term X R p σ) R.freeSlots id := by
  let w := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  let f := pairTest X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
    (fun _ => 1) i j
  have hslots : ∀ q ∈ R.freeSlots,
      q ∉ insert 0 B.base.forkNodes ∧ q ≠ 1 := by
    intro q hq
    refine ⟨freeSlots_disjoint B.comb.fresh hR hq, ?_⟩
    intro hq1
    exact B.comb.route_top hR (hq1 ▸ hq)
  have heq : (fun σ => R.panel w f (B.atTime p σ)) = (fun σ => B.term X R p σ) := by
    funext σ
    exact (mean_term_eq_panel X B hR p hbase σ).symm
  have heq' : (fun σ => R.panel w f (rootPanelAt 0 B.base (fun _ => p) σ)) =
      (fun σ => B.term X R p σ) := by
    simpa only [MeanPanel.atTime] using heq
  change integrateSlots (freeMeasure X.D) (fun σ => R.panel w f σ) R.freeSlots
      (rootPanelAt 0 B.base (fun _ => p) id) = _
  rw [← integrateSlots_rootPanelAt (freeMeasure X.D) (fun σ => R.panel w f σ) 0 B.base
    R.freeSlots hslots (fun _ => p) id]
  rw [heq']

private theorem mean_endpoint_sum {P : Parameters} {i j : ℕ} (hN : NormalizeStatement)
    (X : Sample P) (hC : X.Charts) (B : MeanPanel i j) (x : ℝ) (hx : x ∈ X.region) :
    X.meanRaw i j x = (B.list.map fun R =>
      integrateSlots (freeMeasure X.D) (fun σ => B.term X R (X.mark [] false x) σ)
        R.freeSlots id).sum := by
  let p := X.mark [] false x
  have hdom := mean_domain X hC x hx
  have hbase : StrictAt 0 (jointTree (Fin.elim0, p)) := by
    have hs := mean_strict_of_domain _ hdom
    have hpast : (Fin.elim0 : Fin 0 → Level) = X.past [] x := by
      funext k
      exact Fin.elim0 k
    have hpair : (Fin.elim0, p) = X.times [] false x := by
      apply Prod.ext
      · exact hpast
      · rfl
    rw [hpair]
    exact hs
  have hν : ∀ q, freeMeasure X.D {q} = 0 := by
    have hn : 0 < X.n - 1 := by have := X.hn; omega
    have hN' : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
    exact (hN.1 X.D (X.n - 1) hn hN' X.ht X.hc X.mass).2.2.1
  have ha := mean_assigned X hC B x hx
  have hroute := offResponse_routes X.D X.ht.1 X.Q hν B.comb ha (fun _ => (1 : ℝ))
  have hraw : X.meanRaw i j x = offResponse X.D X.ht.1 X.Q
      ((none, false) : JointName 0) ((none, true) : JointName 0) (fun _ => (1 : ℝ)) i j
      (B.atTime p id B.p) (B.base.retimeClocks (B.atTime p id)) := by
    have hpast : (Fin.elim0 : Fin 0 → Level) = X.past [] x := by
      funext k
      exact Fin.elim0 k
    have hpair : (Fin.elim0, p) = X.times [] false x := by
      apply Prod.ext
      · exact hpast
      · rfl
    have htree : B.base.retimeClocks (B.atTime p id) = jointTree (X.times [] false x) := by
      rw [mean_base_retime, hpair]
    have hpivot : B.atTime p id B.p = X.mark [] false x := by
      rw [mean_atTime_pivot]
    have htest : X.test [] x = (fun _ => (1 : ℝ)) := rfl
    unfold Sample.meanRaw
    rw [htest]
    change offResponse X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
      (fun _ => (1 : ℝ)) i j (X.mark [] false x) (jointTree (X.times [] false x)) =
      offResponse X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
        (fun _ => (1 : ℝ)) i j (B.atTime p id B.p) (B.base.retimeClocks (B.atTime p id))
    exact congrArg₂ (fun q T => offResponse X.D X.ht.1 X.Q
      ((none, false) : JointName 0) ((none, true) : JointName 0) (fun _ => (1 : ℝ)) i j q T)
      hpivot.symm htree.symm
  calc
    X.meanRaw i j x = offResponse X.D X.ht.1 X.Q
        ((none, false) : JointName 0) ((none, true) : JointName 0) (fun _ => (1 : ℝ)) i j
        (B.atTime p id B.p) (B.base.retimeClocks (B.atTime p id)) := hraw
    _ = ((routes 0 B.slots B.base).map (fun R =>
          if OffPair R.tree B.p {i, j} then
            pairRoute X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
              (fun _ => (1 : ℝ)) i j R (B.atTime p id) else 0)).sum := by
      change offResponse X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
          (fun _ => (1 : ℝ)) i j (B.atTime p id B.p) (B.base.retimeClocks (B.atTime p id)) =
        ((routes 0 B.slots B.base).map (fun R =>
          if OffPair R.tree B.p {i, j} then
            pairRoute X.D X.ht.1 X.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
              (fun _ => (1 : ℝ)) i j R (B.atTime p id) else 0)).sum at hroute
      exact hroute
    _ = (B.list.map fun R => pairRoute X.D X.ht.1 X.Q
          ((none, false) : JointName 0) ((none, true) : JointName 0) (fun _ => (1 : ℝ)) i j R
          (B.atTime p id)).sum := by
      simpa only [MeanPanel.list] using
        (mean_map_if_filter (routes 0 B.slots B.base)
          (fun R : MeanRoute => OffPair R.tree B.p {i, j})
          (fun R => pairRoute X.D X.ht.1 X.Q ((none, false) : JointName 0)
            ((none, true) : JointName 0) (fun _ => (1 : ℝ)) i j R (B.atTime p id)))
    _ = (B.list.map fun R =>
          integrateSlots (freeMeasure X.D) (fun σ => B.term X R p σ) R.freeSlots id).sum := by
      apply congrArg List.sum
      exact List.map_congr_left (fun R hR =>
        mean_pairRoute_integral X B (List.mem_filter.mp hR |>.1) p hbase)

mutual
private theorem mean_shared_tree {α : Type} (x y : α) (T : CompactTree α)
    (h : ¬ T.shareLeaf x y) (hx : x ∈ T.labels) (hy : y ∈ T.labels) :
    T.sharedLevel x y ∈ T.forkNodes := by
  cases T with
  | leaf A => exact absurd (show (CompactTree.leaf A).shareLeaf x y from ⟨hx, hy⟩) h
  | fork q cs =>
    exact mean_shared_forest x y q cs h
termination_by structural T

private theorem mean_shared_forest {α : Type} (x y : α) (q : ClockLevel) (cs : CompactForest α)
    (h : ¬ CompactTree.shareLeafForest x y cs) :
    CompactTree.sharedLevelForest x y q cs ∈ insert q (CompactTree.forestForkNodes cs) := by
  cases cs with
  | nil => exact Finset.mem_insert_self _ _
  | cons t ts =>
    have h' : ¬ t.shareLeaf x y ∧ ¬ CompactTree.shareLeafForest x y ts := by
      simpa only [CompactTree.shareLeafForest, not_or] using h
    unfold CompactTree.sharedLevelForest
    split_ifs with hl
    · have := mean_shared_tree x y t h'.1 hl.1 hl.2
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ this)
    · have := mean_shared_forest x y q ts h'.2
      rcases Finset.mem_insert.mp this with e | e
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ e)
termination_by structural cs
end

private theorem mean_list_mem {i j : ℕ} (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ B.list) :
    R ∈ routes 0 B.slots B.base ∧ OffPair R.tree B.p {i, j} := by
  obtain ⟨hr, hoff⟩ := List.mem_filter.mp hR
  exact ⟨hr, of_decide_eq_true hoff⟩

private theorem mean_fresh {i j : ℕ} (B : MeanPanel i j) (R : MeanRoute) (hR : R ∈ B.list) :
    ∀ m ∈ ({i, j} : Finset ℕ), R.tree.sharedLevel (markLeft m) (markRight m) ∈ R.freeSlots := by
  intro m hm
  obtain ⟨hr, hoff⟩ := mean_list_mem B hR
  obtain ⟨h1, h2⟩ := hoff m hm
  have hlab := B.comb.route_labels hr
  have hx : markLeft m ∈ R.tree.labels := by
    rw [hlab]; exact Finset.mem_val.mpr ((active_mark _ _ false).mpr hm)
  have hy : markRight m ∈ R.tree.labels := by
    rw [hlab]; exact Finset.mem_val.mpr ((active_mark _ _ true).mpr hm)
  have hf := mean_shared_tree _ _ R.tree h1 hx hy
  rcases (route_has_slot hr _).mp hf with h | h
  · exact h
  · exact absurd ((mean_base_fork_iff B _).mp h) h2

private theorem mean_free_mass (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  unfold freeMeasure
  rw [measureReal_def, parisiFreeMeasure_univ, ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith only [D.floorRange.1]

private theorem mean_even_one (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    evenReplicaCharge D 1 q = replicaVariance D q := by
  rw [← replica_centered_second D hρ q]
  rfl

private theorem mean_charge_eq {P : Parameters} (X : Sample P) {i j : ℕ} (hij : i ≠ j)
    (R : MeanRoute) {p : Level} (hoff : OffPair R.tree p {i, j}) (σ : Times) :
    meanCharge X i j R σ = frozenReplicaTotal X.D R.tree {i, j} σ 1 := by
  unfold meanCharge frozenReplicaTotal meanLevel
  rw [Finset.sum_pair hij]
  unfold frozenReplicaCharge
  have hi := (hoff i (by simp)).1
  have hj := (hoff j (by simp)).1
  simp only [markLeft, markRight] at hi hj
  simp only [hi, hj, ↓reduceIte, mean_even_one X.D X.ht.1]

private theorem mean_payable {P : Parameters} (X : Sample P) {i j : ℕ} (hij : i ≠ j)
    (B : MeanPanel i j) (R : MeanRoute) (hR : R ∈ B.list) :
    Regular (meanCharge X i j R) ∧
      integrateSlots (freeMeasure X.D) (meanCharge X i j R) R.freeSlots id ≤ 2 * defect X.D := by
  obtain ⟨hr, hoff⟩ := mean_list_mem B hR
  have he : meanCharge X i j R = fun σ => frozenReplicaTotal X.D R.tree {i, j} σ 1 :=
    funext (mean_charge_eq X hij R hoff)
  rw [he]
  refine ⟨frozenReplicaTotal_regular X.D X.ht.1 R.tree {i, j} 1, ?_⟩
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  have hnd : R.freeSlots.Nodup := freeSlots_unique B.comb.fresh hr
  have h := integrateSlots_frozenReplicaTotal_le X.D X.ht.1 (freeMeasure X.D)
    (mean_free_mass X.D) R.freeSlots hnd R.tree {i, j} (mean_fresh B R hR) id 1
  have hcard : (({i, j} : Finset ℕ).card : ℝ) = 2 := by
    rw [Finset.card_pair hij]; norm_num
  have hint : (∫ q, evenReplicaCharge X.D 1 q ∂freeMeasure X.D) ≤ defect X.D := by
    have : (fun q => evenReplicaCharge X.D 1 q) = replicaVariance X.D :=
      funext (mean_even_one X.D X.ht.1)
    rw [this]
    exact replicaVariance_integral_le_defect X.D X.ht.1
  rw [hcard] at h
  linarith

private def meanE {P : Parameters} (X : Sample P) (A : Finset ℕ) (R : MeanRoute) (σ : Times) : ℝ :=
  endpointProductMoment X.D X.ht.1 id (fun _ : JointName 0 → Configuration X.D.N => (1 : ℝ)) A
    (R.tree.retimeClocks σ)

private theorem meanE_meas {P : Parameters} (X : Sample P) (A : Finset ℕ) (R : MeanRoute) :
    Measurable (meanE X A R) := by
  have hF := endpointProductMoment_measurable (Z := Unit) X.D X.ht.1 id measurable_id
    (fun _ (_ : JointName 0 → Configuration X.D.N) => (1 : ℝ)) (fun _ => measurable_const) A
  have h := times_family_eval _ hF R.tree
  exact h.comp ((measurable_const : Measurable fun _ : Times => ()).prodMk measurable_id)

private theorem meanE_bound {P : Parameters} (X : Sample P) (A : Finset ℕ) (R : MeanRoute)
    (σ : Times) : |meanE X A R σ| ≤ (2 : ℝ) ^ A.card := by
  have h := endpointProductMoment_bound X.D X.ht.1 id (B := 2) (C := 1)
    (by norm_num) (by norm_num) (fun _ hx => by simpa using hx)
    (fun _ : JointName 0 → Configuration X.D.N => (1 : ℝ))
    (fun _ => by norm_num) A (R.tree.retimeClocks σ)
  unfold meanE
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem mean_moment_eq {P : Parameters} {i j : ℕ} (X : Sample P) (B : MeanPanel i j)
    (R : MeanRoute) (p : Level) (σ : Times) (hv : B.valid R p σ) :
    B.moment X R p σ = meanE X {i, j} R (B.atTime p σ) := by
  unfold meanE MeanPanel.moment
  rw [endpointProductMoment_ordered _ _ _ _ _ _ hv.2]
  rfl

private theorem mean_atTime_meas {Z : Type} [MeasurableSpace Z] {i j : ℕ} (B : MeanPanel i j)
    (p : Z → Level) (hp : Measurable p) :
    Measurable (fun w : Z × Times => B.atTime (p w.1) w.2) :=
  rootPanelAt_general_measurable 0 B.base (fun z _ => p z) (measurable_pi_iff.mpr fun _ => hp)

private theorem mean_valid_meas {Z : Type} [MeasurableSpace Z] {i j : ℕ} (B : MeanPanel i j)
    (R : MeanRoute) (p : Z → Level) (hp : Measurable p) :
    MeasurableSet {w : Z × Times | B.valid R (p w.1) w.2} :=
  (measurableSet_strict_zero R.tree).preimage (mean_atTime_meas B p hp)

private theorem mean_term_family {Z : Type} [MeasurableSpace Z] {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (p : Z → Level) (hp : Measurable p) :
    Measurable (fun w : Z × Times => B.term X R (p w.1) w.2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Z × Times, |B.term X R (p w.1) w.2| ≤ M := by
  have hγ := mean_atTime_meas B p hp
  have hS := mean_valid_meas B R p hp
  have heq : (fun w : Z × Times => B.term X R (p w.1) w.2) = fun w =>
      if B.valid R (p w.1) w.2 then
        panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (p w.1) w.2) *
          meanE X {i, j} R (B.atTime (p w.1) w.2) else 0 := by
    funext w
    unfold MeanPanel.term
    split_ifs with hv
    · rw [mean_moment_eq X B R _ _ hv]
    · rfl
  have hc := (panelCoefficient_measurable X.D X.Q ((none, false) : JointName 0)
    ((none, true) : JointName 0) {i, j} R).comp hγ
  have hm := (meanE_meas X {i, j} R).comp hγ
  let W := (1 + (1 + ((B.base.size + 2 * B.slots.length : ℕ) : ℝ)) *
    (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ B.slots.length
  have hW : 0 ≤ W * cumulantBound ({i, j} : Finset ℕ) := by
    refine mul_nonneg ?_ (by unfold cumulantBound; positivity)
    have : 0 ≤ (freeMeasure X.D).real univ := measureReal_nonneg
    positivity
  refine ⟨?_, W * cumulantBound ({i, j} : Finset ℕ) * (2 : ℝ) ^ ({i, j} : Finset ℕ).card,
    by positivity, ?_⟩
  · rw [heq]
    exact Measurable.ite hS (hc.mul hm) measurable_const
  · intro w
    rw [show B.term X R (p w.1) w.2 = _ from congrFun heq w]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (panelCoefficient_cap X.D X.Q ((none, false) : JointName 0)
        ((none, true) : JointName 0) {i, j} hR _) (meanE_bound X _ R _) (abs_nonneg _) hW
    · simp only [abs_zero]
      positivity

private theorem mean_term_regular' {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (p : Level) : Regular (fun σ => B.term X R p σ) := by
  obtain ⟨hm, M, hM, hb⟩ := mean_term_family (Z := Unit) X B hR (fun _ => p) measurable_const
  exact ⟨hm.comp ((measurable_const : Measurable fun _ : Times => ()).prodMk measurable_id),
    M, hM, fun σ => by
    simpa only [Real.norm_eq_abs] using hb ((), σ)⟩

private theorem meanLo_meas : Measurable meanLo :=
  (translatedMark_measurable 0).comp (measurable_fst.min measurable_snd)

private theorem meanHi_meas : Measurable meanHi :=
  (translatedMark_measurable 0).comp (measurable_fst.max measurable_snd)

private theorem mean_change_regular {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base) :
    Measurable (Function.uncurry (B.change X R)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z σ, |B.change X R z σ| ≤ M := by
  obtain ⟨h1, M1, hM1, hb1⟩ := mean_term_family X B hR meanHi meanHi_meas
  obtain ⟨h2, M2, hM2, hb2⟩ := mean_term_family X B hR meanLo meanLo_meas
  refine ⟨h1.sub h2, M1 + M2, by positivity, fun z σ => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hb1 (z, σ)) (hb2 (z, σ)))

private theorem mean_motion_regular {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) (R : MeanRoute) :
    Measurable (Function.uncurry (B.motion X R)) ∧
      ∃ M : ℝ, ∀ z σ, |B.motion X R z σ| ≤ M := by
  have heq : Function.uncurry (B.motion X R) = fun w : (ℝ × ℝ) × Times =>
      if B.valid R (meanLo w.1) w.2 ∧ B.valid R (meanHi w.1) w.2 then
        meanE X {i, j} R (B.atTime (meanHi w.1) w.2) -
          meanE X {i, j} R (B.atTime (meanLo w.1) w.2) else 0 := by
    funext w
    change B.motion X R w.1 w.2 = _
    unfold MeanPanel.motion
    split_ifs with hv
    · rw [mean_moment_eq X B R _ _ hv.1, mean_moment_eq X B R _ _ hv.2]
    · rfl
  refine ⟨?_, 2 * (2 : ℝ) ^ ({i, j} : Finset ℕ).card, fun z σ => ?_⟩
  · rw [heq]
    exact Measurable.ite ((mean_valid_meas B R meanLo meanLo_meas).inter
      (mean_valid_meas B R meanHi meanHi_meas))
      (((meanE_meas X _ R).comp (mean_atTime_meas B meanHi meanHi_meas)).sub
        ((meanE_meas X _ R).comp (mean_atTime_meas B meanLo meanLo_meas))) measurable_const
  · change |Function.uncurry (B.motion X R) (z, σ)| ≤ _
    rw [heq]
    dsimp only
    split_ifs
    · exact (abs_sub _ _).trans ((add_le_add (meanE_bound X _ R _) (meanE_bound X _ R _)).trans_eq
        (by ring))
    · simp only [abs_zero]
      positivity

private theorem mean_family_meas {Z : Type} [MeasurableSpace Z] (ν : Measure ClockLevel)
    [IsFiniteMeasure ν] (l : List ClockLevel) (F : Z → Times → ℝ)
    (hF : Measurable (Function.uncurry F)) (σ : Times) :
    Measurable (fun z => integrateSlots ν (F z) l σ) :=
  (measurable_integrateSlots_family ν l (Function.uncurry F) hF).comp measurable_prodMk_right

private theorem mean_read_meas1 {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base) :
    Measurable (B.read X R) := by
  have hfin : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  exact mean_family_meas (freeMeasure X.D) R.freeSlots (B.change X R)
    (mean_change_regular X B hR).1 id

private theorem mean_read_bound {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base) :
    ∃ M : ℝ, ∀ z, |integrateSlots (freeMeasure X.D)
      (fun τ => B.change X R z τ) R.freeSlots id| ≤ M := by
  have hfin : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  obtain ⟨M, hM, hb⟩ := (mean_change_regular X B hR).2
  refine ⟨(freeMeasure X.D).real univ ^ R.freeSlots.length * M, fun z => ?_⟩
  have h := integrateSlots_norm_le (freeMeasure X.D) R.freeSlots (fun τ => B.change X R z τ) hM
    (fun σ => by rw [Real.norm_eq_abs]; exact hb z σ) id
  rw [Real.norm_eq_abs] at h
  exact h

private theorem mean_read_meas {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base) :
    Measurable (B.read X R) ∧ ∃ M : ℝ, ∀ z, |B.read X R z| ≤ M :=
  ⟨mean_read_meas1 X B hR, mean_read_bound X B hR⟩

private theorem mean_list_sum_meas {Z : Type} [MeasurableSpace Z] (l : List MeanRoute)
    (f : MeanRoute → Z → ℝ) (h : ∀ R ∈ l, Measurable (f R) ∧ ∃ M : ℝ, ∀ z, |f R z| ≤ M) :
    Measurable (fun z => (l.map fun R => f R z).sum) ∧
      ∃ M : ℝ, ∀ z, |(l.map fun R => f R z).sum| ≤ M := by
  induction l with
  | nil => exact ⟨by simp, 0, fun z => by simp⟩
  | cons R l ih =>
    obtain ⟨h1, M1, hb1⟩ := h R (List.mem_cons_self ..)
    obtain ⟨h2, M2, hb2⟩ := ih (fun R' hR' => h R' (List.mem_cons_of_mem _ hR'))
    refine ⟨?_, M1 + M2, fun z => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact h1.add h2
    · simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (hb1 z) (hb2 z))

private theorem mean_sum_map_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem mean_read_split {P : Parameters} {i j : ℕ}
    (X : Sample P) (B : MeanPanel i j) (z : ℝ × ℝ) :
    (B.list.map fun R => B.read X R z).sum =
      (B.list.map fun R => integrateSlots (freeMeasure X.D)
        (fun σ => B.term X R (meanHi z) σ) R.freeSlots id).sum -
      (B.list.map fun R => integrateSlots (freeMeasure X.D)
        (fun σ => B.term X R (meanLo z) σ) R.freeSlots id).sum := by
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  rw [← mean_sum_map_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  have hr := (mean_list_mem B hR).1
  exact integrateSlots_sub (freeMeasure X.D) R.freeSlots _ _
    (mean_term_regular' X B hr _) (mean_term_regular' X B hr _) id

private theorem mean_delta_eq {P : Parameters} {i j : ℕ} (hN : NormalizeStatement)
    (X : Sample P) (hC : X.Charts) (B : MeanPanel i j) (z : ℝ × ℝ)
    (h1 : z.1 ∈ X.region) (h2 : z.2 ∈ X.region) :
    Sample.delta (X.meanRaw i j) z =
      (if z.1 ≤ z.2 then (1 : ℝ) else -1) * (B.list.map fun R => B.read X R z).sum := by
  rw [mean_read_split]
  unfold Sample.delta
  have hmark : ∀ x, X.mark [] false x = translatedMark 0 x := fun _ => rfl
  rw [mean_endpoint_sum hN X hC B z.2 h2, mean_endpoint_sum hN X hC B z.1 h1, hmark, hmark]
  unfold meanHi meanLo
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h, one_mul]
  · have h' : z.2 ≤ z.1 := le_of_lt (not_le.mp h)
    rw [min_eq_right h', max_eq_left h']
    ring

end

public theorem MeanStamp : SKSharp.Low.MeanStampStatement := by
  intro hN P g X hGeo hCharts hSquare i j hij B
  have hfin : IsFiniteMeasure X.square := hSquare.finite
  have hsum := mean_list_sum_meas B.list (fun R z => B.read X R z)
    (fun R hR => mean_read_meas X B (mean_list_mem B hR).1)
  obtain ⟨hsm, M, hM⟩ := hsum
  have hae : ∀ᵐ z ∂X.square, Sample.delta (X.meanRaw i j) z =
      (if z.1 ≤ z.2 then (1 : ℝ) else -1) * (B.list.map fun R => B.read X R z).sum := by
    filter_upwards [hSquare.supported] with z hz
    exact mean_delta_eq hN X hCharts B z hz.1 hz.2.1
  refine ⟨?_, ?_, fun R hR => mean_fresh B R hR, ?_, fun R hR => mean_payable X hij B R hR⟩
  · filter_upwards [hae] with z hz
    rw [hz, abs_mul]
    split_ifs <;> simp
  · have hsgn : Measurable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_const measurable_const
    refine (Integrable.of_bound (hsgn.mul hsm).aestronglyMeasurable M
      (.of_forall fun z => ?_)).congr (hae.mono fun z hz => hz.symm)
    show |(if z.1 ≤ z.2 then (1 : ℝ) else -1) * (B.list.map fun R => B.read X R z).sum| ≤ M
    rw [abs_mul]
    have : |(if z.1 ≤ z.2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]
    exact hM z
  · intro R hR f hf
    have hr := (mean_list_mem B hR).1
    rcases hf with rfl | hf
    · obtain ⟨hm, M, -, hb⟩ := mean_change_regular X B hr
      exact ⟨hm, M, hb⟩
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      exact mean_motion_regular X B R
end SKSharp.Lower.Proofs
