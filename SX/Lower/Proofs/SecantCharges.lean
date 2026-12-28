module
public import SX.Lower.Statements.Secant
public import HeatPairTrialMarginal
public import PlacementComb
public import KSpineOutsideTrim
public import KSpineRetainedLocality
public import SitesCombReadout
public import KCompactClockGate
public import KCompactRetimingTrim
public import KScalarSymbolicSlot
public import HeatTrimSelected
public import HeatTrimFacts
public import KSitesSpineProjection
public import KPlacementRectangleWeight
public import HeatTrialExpansion

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames SKSharp.Path
open SKSharp.Thermal
open scoped Classical Topology

private theorem namedEvalBridge {D : Trial} (ht : 0 < D.ρ) {Z : Type}
    (T : CompactTree Z) (ho : T.orderedForks) (M : Finset Z) {u v : Z}
    (hu : u ∈ M) (hv : v ∈ M) (F : PairSpin D → ℝ) :
    T.namedEval (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s
        (fun w => F (w u, w v)) =
      Heat.Spine.namedTrialEndpoint D ht M
        (fun a => F (readAssignment a u, readAssignment a v)) T := by
  unfold CompactTree.namedEval Heat.Spine.namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hu, read_mem _ hv]

private theorem namedEval_repr {D : Trial} (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (Name O → Configuration D.N)),
      ∀ F : (Name O → Configuration D.N) → ℝ,
        T.namedEval (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s F = ∫ σ, F (Φ σ) ∂μ :=
  ⟨Outcome (Configuration D.N) (shapeOf T).1, inferInstance, inferInstance,
    outcomeSingleton (S := Configuration D.N) (shapeOf T).1,
    spinLaw (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2,
    spinLaw_probability _ _ _ _ _, readName (shapeOf T).1, fun _ => rfl⟩

private theorem namedEvalCenteredCauchy {D : Trial} {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hν : ∀ q, freeMeasure D {q}=0) {O : Type}
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (u v : Name O) (hu : u ∈ T.labels) (hv : v ∈ T.labels) (hne : u ≠ v)
    (hs : ¬ T.shareLeaf u v) (G : (Name O → Configuration D.N) → ℝ) :
    |T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s (fun w =>
      (overlap D.N (w u) (w v) - expectedSelfOverlap D (T.sharedLevel u v)) * G w)| ≤
      Real.sqrt (replicaVariance D (T.sharedLevel u v)) *
        Real.sqrt (T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s
          (fun w => (G w)^2)) := by
  classical
  let q := T.sharedLevel u v
  let f (w : Name O → Configuration D.N) := overlap D.N (w u) (w v) - expectedSelfOverlap D q
  let H (w : Name O → Configuration D.N) := f w ^ 2
  have hPair : T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s H =
      replicaVariance D q := by
    let F : PairSpin D → ℝ := fun z => (overlap D.N z.1 z.2 - expectedSelfOverlap D q)^2
    have hp := Heat.Spine.trialNamedEndpoint_pair D hn hN hρ hc hν T ho hd hne hu hv hs F
    dsimp only at hp
    calc
      _ = Heat.Spine.namedTrialEndpoint D hρ.1 _
            (fun a => F (readAssignment a u, readAssignment a v)) T :=
          namedEvalBridge hρ.1 T ho _ (by simp) (by simp) F
      _ = ∫ ω, F ω.2 ∂replicaLaw D q := hp
      _ = replicaVariance D q := by
        simpa only [F, q, centeredOverlap] using replica_centered_second D hρ.1 q
  obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := namedEval_repr hρ.1 T
  have hCS := Energy.integral_abs_le_sqrt_mul (μ := μ)
    (f := fun z => f (Φ z) * G (Φ z))
    (A := fun z => f (Φ z)^2) (B := fun z => (G (Φ z))^2)
    Integrable.of_finite Integrable.of_finite
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun z => by rw [abs_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs])
  have hA : (∫ z, f (Φ z)^2 ∂μ) = replicaVariance D q :=
    (hrepr H).symm.trans hPair
  have hB : (∫ z, (G (Φ z))^2 ∂μ) =
      T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s (fun w => (G w)^2) :=
    (hrepr (fun w => (G w)^2)).symm
  have hprod : T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s
      (fun w => f w * G w) = ∫ z, f (Φ z) * G (Φ z) ∂μ := hrepr _
  rw [hA, hB] at hCS
  change |T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s
      (fun w => f w * G w)| ≤ _
  rw [hprod]
  exact abs_integral_le_integral_abs.trans hCS

private theorem namedEval_bridgeM {D : Trial} (ht : 0 < D.ρ) {Z : Type} (T : CompactTree Z)
    (ho : T.orderedForks) (M : Finset Z) (H : (Z → Configuration D.N) → ℝ)
    (hH : ∀ w w', (∀ z ∈ M, w z = w' z) → H w = H w') :
    T.namedEval (trialCompleted D ht) D.profile.val D.s H =
      Heat.Spine.namedTrialEndpoint D ht M (fun a => H (fun z => readAssignment a z)) T := by
  unfold CompactTree.namedEval Heat.Spine.namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  apply hH
  intro y hy
  rw [read_mem _ hy]

private theorem namedEval_trim_congr {n : ℕ} {D : Trial} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    {Z : Type} (M : Finset Z) (T₁ T₂ : CompactTree Z) (h₁o : T₁.orderedForks)
    (h₂o : T₂.orderedForks) (h₁d : T₁.labels.Nodup) (h₂d : T₂.labels.Nodup)
    (hM : ∀ z ∈ M, z ∈ T₂.labels) (hne : M.Nonempty)
    (htrim : T₁.trimKeep (fun z => z ∈ M) = T₂.trimKeep (fun z => z ∈ M))
    (H : (Z → Configuration D.N) → ℝ) (hH : ∀ w w', (∀ z ∈ M, w z = w' z) → H w = H w') :
    T₁.namedEval (trialCompleted D ht.1) D.profile.val D.s H =
      T₂.namedEval (trialCompleted D ht.1) D.profile.val D.s H := by
  classical
  rw [namedEval_bridgeM ht.1 T₁ h₁o M H hH, namedEval_bridgeM ht.1 T₂ h₂o M H hH]
  obtain ⟨m, hm⟩ := hne
  cases h2 : T₂.trimKeep (fun z => z ∈ M) with
  | none =>
    have h0 := CompactTree.trimKeep_none_label_filter _ T₂ h2
    rw [@Multiset.filter_eq_nil _ (fun z => z ∈ M) (fun _ => Classical.propDecidable _)] at h0
    exact absurd hm (h0 m (hM m hm))
  | some U =>
    have h1 : T₁.trimKeep (fun z => z ∈ M) = some U := htrim.trans h2
    have hf1 := CompactTree.trimKeep_facts _ 0 T₁ h₁o U h1
    have hf2 := CompactTree.trimKeep_facts _ 0 T₂ h₂o U h2
    have hM1 : ∀ z ∈ M, z ∈ T₁.labels := by
      intro z hz
      have hU : z ∈ U.labels := by
        rw [hf2.labels, @Multiset.mem_filter _ (fun z => z ∈ M) (fun _ => Classical.propDecidable _)]
        exact ⟨hM z hz, hz⟩
      rw [hf1.labels, @Multiset.mem_filter _ (fun z => z ∈ M)
        (fun _ => Classical.propDecidable _)] at hU
      exact hU.1
    rw [Heat.Spine.trialNamedEndpoint_trim D hn hN ht hc hν M _ T₁ U h₁o
        (fun z hz => Multiset.count_eq_one_of_mem h₁d (hM1 z hz)) h1,
      Heat.Spine.trialNamedEndpoint_trim D hn hN ht hc hν M _ T₂ U h₂o
        (fun z hz => Multiset.count_eq_one_of_mem h₂d (hM z hz)) h2]

private abbrev sideSet (j : ℕ) : Finset (Name (JointName j)) :=
  Finset.univ.image (fun p : Fin j × Bool => (Sum.inl (some p.1, p.2) : Name (JointName j)))

private theorem ignore_agree {D : Trial} {j : ℕ} (G : JointTest j D.N)
    (hG : IgnoresMovingPair (D := D) G (none,false) (none,true))
    (w w' : Name (JointName j) → Configuration D.N) (h : ∀ z ∈ sideSet j, w z = w' z) :
    G (old w) = G (old w') := by
  apply hG
  intro o h1 h2
  obtain ⟨i, c⟩ := o
  cases i with
  | none =>
    cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
  | some i =>
    exact h _ (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)

private theorem gen_bound {n j : ℕ} {D : Trial} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (G : JointTest j D.N) (hG : IgnoresMovingPair (D := D) G (none,false) (none,true))
    (J : CompactTree (Name (JointName j))) (hJo : J.orderedForks) (hJd : J.labels.Nodup)
    (hM : ∀ z ∈ sideSet j, z ∈ J.labels) (hne : (sideSet j).Nonempty)
    (T : CompactTree (Name (JointName j)))
    (hTo : (T.retimeClocks (trialClockEquiv D hc).symm).orderedForks)
    (hf : (mark 0 false : Name (JointName j)) ∈ T.labels)
    (htr : (mark 0 true : Name (JointName j)) ∈ T.labels)
    (htrim : (T.retimeClocks (trialClockEquiv D hc).symm).trimKeep (fun z => z ∈ sideSet j) =
      J.trimKeep (fun z => z ∈ sideSet j)) :
    scalarClockResponse D hc ht.1 G 0 T = 0 ∨
    (T.labels.Nodup ∧ ¬ T.shareLeaf (mark 0 false) (mark 0 true) ∧
      |scalarClockResponse D hc ht.1 G 0 T| ≤
        Real.sqrt (replicaVariance D ((trialClockEquiv D hc).symm
          (T.sharedLevel (mark 0 false) (mark 0 true)))) *
        Real.sqrt (jointExpect D ht.1 J (fun w => |G w|^2))) := by
  by_cases hcond : T.labels.Nodup ∧ ¬ T.shareLeaf (mark 0 false) (mark 0 true)
  · right
    refine ⟨hcond.1, hcond.2, ?_⟩
    set ψ := (trialClockEquiv D hc).symm with hψ
    set T' := T.retimeClocks ψ with hT'
    have hψ1 : ψ 1 = 1 := by
      have h1 : (trialClockEquiv D hc) 1 = 1 := by
        rw [trialClockEquiv_eq]
        exact (CompactRow.trialVarianceClock_properties D hc).2.2.2
      rw [hψ, Homeomorph.symm_apply_eq]
      exact h1.symm
    have hT : T'.retimeClocks (varianceMap D) = T := CompactTree.retime_warp D hc T
    have hT'd : T'.labels.Nodup := by rw [hT', CompactTree.retime_labels]; exact hcond.1
    have hT's : ¬ T'.shareLeaf (mark 0 false) (mark 0 true) := by
      rw [hT', CompactTree.retime_shareLeaf]; exact hcond.2
    have key : scalarClockResponse D hc ht.1 G 0 T = response D ht.1 G 0 T' := by
      conv_lhs => rw [← hT]
      rw [scalarClockResponse_on_physical D hc ht.1 G 0 T' hTo hT'd]
      exact ite_eq_right_iff.mpr (fun h => absurd h hT's)
    have hsl : T'.sharedLevel (mark 0 false) (mark 0 true) =
        ψ (T.sharedLevel (mark 0 false) (mark 0 true)) :=
      CompactTree.retime_sharedLevel ψ hψ1 _ _ T
    have hcs := namedEvalCenteredCauchy hn hN ht hc hν T' hTo hT'd (mark 0 false) (mark 0 true)
      (by rw [hT', CompactTree.retime_labels]; exact hf)
      (by rw [hT', CompactTree.retime_labels]; exact htr) (by simp [mark]) hT's
      (fun w => G (old w))
    have hsq : T'.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => (G (old w))^2) =
        jointExpect D ht.1 J (fun w => |G w|^2) := by
      unfold jointExpect
      rw [namedEval_trim_congr hn hN ht hc hν (sideSet j) T' J hTo hJo hT'd hJd hM hne htrim]
      · congr 1
        funext w
        show _ = |G (old w)|^2
        rw [sq_abs]
      · intro w w' h
        rw [ignore_agree G hG w w' h]
    rw [hsq] at hcs
    rw [key, ← hsl]
    exact hcs
  · left
    unfold scalarClockResponse
    split_ifs
    rfl

private theorem jointOrderedOfDomain {D : Trial} {j : ℕ} (τ : JointTimes j)
    (h : τ ∈ jointDomain D j (· < ·)) : (jointTree τ).orderedForks := by
  simp only [jointDomain, Set.mem_ofPred_eq] at h
  obtain ⟨hpw, hmem⟩ := h
  have hlist : (jointPast τ.1).map Prod.fst ++ [τ.2] = List.ofFn τ.1 ++ [τ.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hS : Placement.StrictAt 0 (jointTree τ) := by
    unfold jointTree
    rw [Placement.comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
    exact (hmem b hb).1.1
  exact hS.2

private abbrev secNames {Z : Type} (x y : Z) (b : List (ClockLevel × Z × Z)) : List Z :=
  (b.flatMap fun w => [w.2.1, w.2.2]) ++ [x, y]

private theorem secNamesCons {Z : Type} (x y : Z) (q : ClockLevel) (c d : Z)
    (b : List (ClockLevel × Z × Z)) :
    secNames x y ((q,c,d)::b) = c :: d :: secNames x y b := by
  simp [secNames]

private theorem secLabelsEq {Z : Type} (x y : Z) (p : ClockLevel)
    (b : List (ClockLevel × Z × Z)) :
    (Placement.combTree x y p b).labels = (secNames x y b : Multiset Z) := by
  rw [Placement.comb_labels]
  simp only [secNames]
  rfl

private theorem secMemLabels {Z : Type} (x y : Z) (p : ClockLevel)
    (b : List (ClockLevel × Z × Z)) (z : Z) :
    z ∈ (Placement.combTree x y p b).labels ↔ z ∈ secNames x y b := by
  rw [secLabelsEq, Multiset.mem_coe]

private theorem secNodupHead {Z : Type} (x y : Z) (q : ClockLevel) (c d : Z)
    (b : List (ClockLevel × Z × Z))
    (h : (secNames x y ((q,c,d)::b)).Nodup) :
    c ≠ d ∧ c ∉ secNames x y b ∧ d ∉ secNames x y b ∧ (secNames x y b).Nodup := by
  rw [secNamesCons] at h
  obtain ⟨hcd, h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd, h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self),
    fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem secSharedBase {Z : Type} (x y : Z) (p : ClockLevel) :
    ∀ b : List (ClockLevel × Z × Z), (secNames x y b).Nodup →
      (Placement.combTree x y p b).sharedLevel x y = p := by
  intro b
  induction b with
  | nil =>
    intro hnd
    have hxy : x ≠ y := by
      intro e
      subst e
      simp [secNames] at hnd
    simp [Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
      CompactTree.labels, hxy, Ne.symm hxy]
  | cons z b ih =>
    intro hnd
    obtain ⟨q,c,d⟩ := z
    obtain ⟨hcd,hc,hd,hN⟩ := secNodupHead x y q c d b hnd
    have hx : x ∈ secNames x y b := by simp [secNames]
    have hy : y ∈ secNames x y b := by simp [secNames]
    have hxc : x ≠ c := fun e => hc (e ▸ hx)
    have hyc : y ≠ c := fun e => hc (e ▸ hy)
    have hxd : x ≠ d := fun e => hd (e ▸ hx)
    have hyd : y ≠ d := fun e => hd (e ▸ hy)
    have hI := ih hN
    rw [Placement.comb_cons]
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
      CompactTree.labels, secMemLabels, hI, hx, hy, hxc, hyc, hxd, hyd]

private theorem secNotShareComb {Z : Type} (x y : Z) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × Z × Z)) (a c : Z), a ≠ c →
      ¬ (Placement.combTree x y p b).shareLeaf a c := by
  intro b
  induction b with
  | nil =>
    intro a c hac h
    simp only [Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.shareLeaf, CompactTree.shareLeafForest, CompactTree.twig,
      Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
  | cons z b ih =>
    intro a c hac h
    obtain ⟨q,c',d'⟩ := z
    rw [Placement.comb_cons] at h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, CompactTree.twig,
      Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | h3
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
    · exact ih a c hac h3

private def secJointList {j : ℕ} (τ : JointTimes j) : List (Name (JointName j)) :=
  (jointPast τ.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none,false), Sum.inl (none,true)]

private theorem secPastMemForm {j : ℕ} (τ : JointTimes j) (a : Name (JointName j))
    (h : a ∈ (jointPast τ.1).flatMap fun z => [z.2.1,z.2.2]) :
    ∃ i c, a = Sum.inl (some i,c) := by
  obtain ⟨z,hz,ha⟩ := List.mem_flatMap.mp h
  unfold jointPast at hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i,false,rfl⟩
  · exact ⟨i,true,rfl⟩

private theorem secPastNodup {j : ℕ} (τ : JointTimes j) :
    ((jointPast τ.1).flatMap fun z => [z.2.1,z.2.2]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold jointPast at hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem secJointListNodup {j : ℕ} (τ : JointTimes j) : (secJointList τ).Nodup := by
  unfold secJointList
  rw [List.nodup_append']
  refine ⟨secPastNodup τ, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i,c,rfl⟩ := secPastMemForm τ a ha
  simp at hb

private theorem secJointLabels {j : ℕ} (τ : JointTimes j) :
    (jointTree τ).labels = (secJointList τ : Multiset (Name (JointName j))) := by
  unfold jointTree secJointList
  rw [secLabelsEq]

private theorem secJointNodup {j : ℕ} (τ : JointTimes j) : (jointTree τ).labels.Nodup := by
  rw [secJointLabels]
  exact Multiset.coe_nodup.mpr (secJointListNodup τ)

private theorem secJointBaseShare {j : ℕ} (τ : JointTimes j) :
    (jointTree τ).sharedLevel (Sum.inl (none,false)) (Sum.inl (none,true)) = τ.2 := by
  unfold jointTree
  apply secSharedBase
  exact secJointListNodup τ

private theorem secJointSide {j : ℕ} (τ : JointTimes j) :
    ∀ z ∈ sideSet j, z ∈ (jointTree τ).labels := by
  intro z hz
  obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.mp hz
  rw [secJointLabels, Multiset.mem_coe]
  unfold secJointList
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(τ.1 i, Sum.inl (some i,false),
    Sum.inl (some i,true)), ?_, ?_⟩)
  · unfold jointPast
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · cases c <;> simp

private theorem secJointMem {j : ℕ} (τ : JointTimes j) (c : Bool) :
    (Sum.inl (none, c) : Name (JointName j)) ∈ (jointTree τ).labels := by
  rw [secJointLabels, Multiset.mem_coe]
  unfold secJointList
  cases c <;> simp

private theorem comb_retime {Z : Type} (σ : ClockLevel → ClockLevel) :
    ∀ l : List (ClockLevel × Z × Z),
      Placement.comb (l.map (fun z => (σ z.1, z.2))) = (Placement.comb l).retimeClocks σ
  | [] => rfl
  | (q, c, d) :: l => by
    simp only [List.map_cons, Placement.comb, Spine.retimeClocks, comb_retime σ l]
    rfl

private theorem jointPast_comp {j : ℕ} (σ : ClockLevel → ClockLevel) (u : Fin j → Level) :
    jointPast (fun i => σ (u i)) = (jointPast u).map (fun z => (σ z.1, z.2)) := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem cut_retime {Z : Type} (σ : ClockLevel → ClockLevel) :
    ∀ (S : Spine Z) (a : ClockLevel), (S.retimeClocks σ).cut (σ a) = σ (S.cut a)
  | .hole, _ => rfl
  | .fork q _ S _, _ => cut_retime σ S q

private theorem forkNodes_plug_leaf {Z : Type} (A B : Multiset Z) :
    ∀ S : Spine Z, (S.plug (.leaf A)).forkNodes = (S.plug (.leaf B)).forkNodes
  | .hole => rfl
  | .fork q L S R => by
    simp only [Spine.plug, CompactTree.forkNodes, CompactForest.forkNodes_append,
      CompactTree.forestForkNodes, forkNodes_plug_leaf A B S]

private theorem trim_leaf_zero {Z : Type} (keep : Z → Prop) :
    (CompactTree.leaf (0 : Multiset Z)).trimKeep keep = none := by
  simp [CompactTree.trimKeep]

private theorem trim_twig {Z : Type} (keep : Z → Prop) (z : Z) (h : ¬ keep z) :
    (CompactTree.twig z).trimKeep keep = none := by
  simp [CompactTree.trimKeep, CompactTree.twig, h]

private theorem trim_pair {Z : Type} (keep : Z → Prop) (x y : Z) (q : ClockLevel)
    (hx : ¬ keep x) (hy : ¬ keep y) :
    (SKSharp.Scalar.scalarPairTree x y q).trimKeep keep = none := by
  simp [SKSharp.Scalar.scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep,
    trim_twig keep x hx, trim_twig keep y hy]

private theorem trim_transport {Z : Type} (ψ : ClockLevel → ClockLevel) (keep : Z → Prop)
    (S₀ C : Spine Z) (hC : S₀.retimeClocks ψ = C) (T : CompactTree Z)
    (h : T.trimKeep keep = (S₀.plug (.leaf 0)).trimKeep keep) :
    (T.retimeClocks ψ).trimKeep keep = (C.plug (.leaf 0)).trimKeep keep := by
  rw [CompactTree.retime_trim, h, ← CompactTree.retime_trim, Spine.retime_plug, hC]
  rfl

private theorem mark_not_side {j : ℕ} (c : Bool) :
    ¬ ((mark 0 c : Name (JointName j)) ∈ sideSet j) := by
  simp [sideSet, mark]

private theorem none_not_side {j : ℕ} (c : Bool) :
    ¬ ((Sum.inl (none, c) : Name (JointName j)) ∈ sideSet j) := by
  simp [sideSet]

public theorem SecantCharges : SKSharp.Low.SecantChargesStatement := by
  intro hnorm P G B X hGeo hCharts hMom s hs x hx
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  have hν : ∀ q, freeMeasure X.D {q} = 0 :=
    Placement.trialFree_atomless X.D (CompactRow.trialVarianceClock_properties X.D X.hc).2.1 X.mass
  have hdepEq : SKSharp.Low.depth (SKSharp.Low.row s) = s.length := by
    simp only [SKSharp.Low.depth, SKSharp.Low.row, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hdep : SKSharp.Low.depth (SKSharp.Low.row s) ≤ X.d := by rw [hdepEq]; omega
  set j := (SKSharp.Low.row s).length with hj
  set keepM : Name (JointName j) → Prop := fun z => z ∈ sideSet j with hkeepM
  set price := Sides.price s.length B with hprice
  have hp1 : 1 ≤ price := one_le_pow₀ (by norm_num)
  have hsqrt : ∀ E : ℝ, E ≤ price → Real.sqrt E ≤ price := fun E hE =>
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set G' := X.test (SKSharp.Low.row s) x with hG'
  have hG : IgnoresMovingPair (D := X.D) G' (none,false) (none,true) := hCharts.ignore _ x
  have hE : ∀ e, jointExpect X.D X.ht.1 (jointTree (X.times (SKSharp.Low.row s) e x))
      (fun w => |G' w|^2) ≤ price := by
    intro e
    have h := hMom.high (SKSharp.Low.row s) hdep e x hx 2 (by norm_num) (by norm_num)
    rw [hdepEq] at h
    exact h
  have hTo : ∀ e, (jointTree (X.times (SKSharp.Low.row s) e x)).orderedForks := fun e =>
    jointOrderedOfDomain _ (hCharts.strict _ hdep e x hx)
  set ψ := (trialClockEquiv X.D X.hc).symm with hψ
  have hψmono : StrictMono ψ := trialClockEquiv_symm_strictMono X.D X.hc
  have hψv : ∀ q, ψ (varianceMap X.D q) = q := by
    intro q
    rw [hψ, ← trialClockEquiv_eq X.D X.hc]
    exact Homeomorph.symm_apply_apply _ q
  have hψ0 : ψ 0 = 0 := by
    have h0 : varianceMap X.D 0 = 0 := (CompactRow.trialVarianceClock_properties X.D X.hc).2.2.1
    have := hψv 0
    rw [h0] at this
    exact this
  set J := jointTree (X.times (SKSharp.Low.row s) false x) with hJ
  have hJo := hTo false
  have hJd : J.labels.Nodup := secJointNodup _
  have hJM := secJointSide (X.times (SKSharp.Low.row s) false x)
  have hne : (sideSet j).Nonempty := by
    have hpos : 0 < j := by simp [hj, SKSharp.Low.row]
    exact ⟨Sum.inl (some ⟨0, hpos⟩, false),
      Finset.mem_image.mpr ⟨(⟨0, hpos⟩, false), Finset.mem_univ _, rfl⟩⟩
  set C : Spine (Name (JointName j)) :=
    Placement.comb (jointPast (X.past (SKSharp.Low.row s) x)) with hC
  set S₀ := X.secSpine s x with hS₀
  have hS₀C : S₀.retimeClocks ψ = C := by
    show (Placement.comb (jointPast (fun i =>
      varianceMap X.D (X.past (SKSharp.Low.row s) x i)))).retimeClocks ψ = C
    rw [← comb_retime, jointPast_comp, List.map_map, hC]
    congr 1
    conv_rhs => rw [← List.map_id (jointPast (X.past (SKSharp.Low.row s) x))]
    apply List.map_congr_left
    intro z _
    simp [hψv]
  have hJplug : J = C.plug (SKSharp.Scalar.scalarPairTree (Sum.inl (none,false))
      (Sum.inl (none,true)) (X.mark (SKSharp.Low.row s) false x)) := rfl
  have hJtrim : J.trimKeep keepM = (C.plug (.leaf 0)).trimKeep keepM := by
    rw [hJplug]
    apply Spine.trim_plug_congr
    rw [trim_pair keepM _ _ _ (none_not_side false) (none_not_side true), trim_leaf_zero]
  have htr : ∀ T : CompactTree (Name (JointName j)),
      T.trimKeep keepM = (S₀.plug (.leaf 0)).trimKeep keepM →
      (T.retimeClocks ψ).trimKeep keepM = J.trimKeep keepM := by
    intro T h
    rw [trim_transport ψ keepM S₀ C hS₀C T h, hJtrim]
  have hgen := fun T hTo' hf ht' htrim' =>
    gen_bound hn hN X.ht X.hc hν G' hG J hJo hJd hJM hne T hTo' hf ht' htrim'
  refine ⟨fun e => ?_, fun z hz => ?_, fun e T hpl R hR hcap => ?_⟩
  ·
    set τ := X.times (SKSharp.Low.row s) e x with hτ
    have hτ2 : τ.2 = X.mark (SKSharp.Low.row s) e x := rfl
    have hd := secJointNodup τ
    have hsh : ¬ (jointTree τ).shareLeaf (Sum.inl (none,false)) (Sum.inl (none,true)) :=
      secNotShareComb _ _ _ _ _ _ (by simp)
    have hcs := namedEvalCenteredCauchy hn hN X.ht X.hc hν (jointTree τ) (hTo e) hd _ _
      (secJointMem τ false) (secJointMem τ true) (by simp) hsh (fun w => G' (old w))
    rw [secJointBaseShare, hτ2] at hcs
    have hsq : (jointTree τ).namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
        (fun w => (G' (old w))^2) = jointExpect X.D X.ht.1 (jointTree τ) (fun w => |G' w|^2) := by
      unfold jointExpect
      congr 1
      funext w
      show _ = |G' (old w)|^2
      rw [sq_abs]
    rw [hsq] at hcs
    have hid : X.obs (SKSharp.Low.row s) e x - expectedSelfOverlap X.D
        (X.mark (SKSharp.Low.row s) e x) * X.Y (SKSharp.Low.row s) e x =
        (jointTree τ).namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (fun w =>
          (overlap X.D.N (w (Sum.inl (none,false))) (w (Sum.inl (none,true))) -
            expectedSelfOverlap X.D (X.mark (SKSharp.Low.row s) e x)) * G' (old w)) := by
      obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := namedEval_repr X.ht.1 (jointTree τ)
      unfold SKSharp.Low.Sample.obs SKSharp.Low.Sample.Y jointExpect
      rw [hrepr, hrepr, hrepr, ← integral_const_mul,
        ← integral_sub Integrable.of_finite Integrable.of_finite]
      congr 1
      funext σ
      simp only [timesOverlap, old]
      ring
    rw [hid]
    calc _ ≤ _ := hcs
      _ ≤ Real.sqrt (replicaVariance X.D (X.mark (SKSharp.Low.row s) e x)) * price :=
          mul_le_mul_of_nonneg_left (hsqrt _ (hE e)) (Real.sqrt_nonneg _)
      _ = price * X.secSigma (X.secPos s x e) := by
          rw [mul_comm]
          show _ = price * Real.sqrt (replicaVariance X.D
            (ψ (varianceMap X.D (X.mark (SKSharp.Low.row s) e x))))
          rw [hψv]
  ·
    have hzC : C.cut 0 < ψ z := by
      have h1 := cut_retime ψ S₀ 0
      rw [hψ0, hS₀C] at h1
      rw [h1]
      exact hψmono hz
    set Tz := S₀.pairChart (mark 0 false) (mark 0 true) z with hTz
    have hTzr : Tz.retimeClocks ψ =
        C.plug (SKSharp.Scalar.scalarPairTree (mark 0 false) (mark 0 true) (ψ z)) := by
      show (S₀.plug _).retimeClocks ψ = _
      rw [Spine.retime_plug, hS₀C]
      rfl
    have hTo' : (Tz.retimeClocks ψ).orderedForks := by
      rw [hTzr]
      have hJo' : (C.plug (SKSharp.Scalar.scalarPairTree (Sum.inl (none,false))
          (Sum.inl (none,true)) (X.mark (SKSharp.Low.row s) false x))).orderedForks := hJo
      refine C.strict_plug_replace _ _ 0 hJo' ?_ ?_
      · simp [SKSharp.Scalar.scalarPairTree, CompactTree.orderedForks, CompactTree.orderedForest,
          CompactTree.twig]
      · intro r cs h
        have e : ψ z = r := (CompactTree.fork.inj h).1
        exact e ▸ hzC
    have hlab : ∀ c, (mark 0 c : Name (JointName j)) ∈ Tz.labels := by
      intro c
      apply Spine.mem_plug
      cases c <;> simp [SKSharp.Scalar.scalarPairTree, CompactTree.twig, CompactTree.labels,
        CompactTree.forestLabels]
    have htrim : Tz.trimKeep keepM = (S₀.plug (.leaf 0)).trimKeep keepM := by
      apply Spine.trim_plug_congr
      rw [trim_pair keepM _ _ _ (mark_not_side false) (mark_not_side true), trim_leaf_zero]
    show |scalarClockResponse X.D X.hc X.ht.1 G' 0 Tz| ≤ price * X.secSigma z
    rcases hgen Tz hTo' (hlab false) (hlab true) (htr Tz htrim) with h0 | ⟨hd, hsh, hb⟩
    · rw [h0, abs_zero]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    · have hsl : Tz.sharedLevel (mark 0 false) (mark 0 true) = z :=
        (chart_pair_geometry (mark 0 false) (mark 0 true) (by simp [mark]) S₀ z
          (S₀.omitsOutside_of_plug_nodup _ hd (by simp [SKSharp.Scalar.scalarPairTree,
            CompactTree.twig, CompactTree.labels, CompactTree.forestLabels]))).2
      rw [hsl] at hb
      calc _ ≤ _ := hb
        _ ≤ X.secSigma z * price :=
            mul_le_mul_of_nonneg_left (hsqrt _ (hE false)) (Real.sqrt_nonneg _)
        _ = price * X.secSigma z := mul_comm _ _
  ·
    have close : ∀ U : CompactTree (Name (JointName j)),
        (U.retimeClocks ψ).orderedForks → (mark 0 false : Name (JointName j)) ∈ U.labels →
        (mark 0 true : Name (JointName j)) ∈ U.labels →
        U.trimKeep keepM = (S₀.plug (.leaf 0)).trimKeep keepM →
        (U.labels.Nodup → ¬ U.shareLeaf (mark 0 false) (mark 0 true) →
          U.sharedLevel (mark 0 false) (mark 0 true) ∈ (T.plug (.leaf 0)).forkNodes) →
        |scalarClockResponse X.D X.hc X.ht.1 G' 0 U| ≤ price * R := by
      intro U hUo hf ht' htrim hmem
      rcases hgen U hUo hf ht' (htr U htrim) with h0 | ⟨hd, hsh, hb⟩
      · rw [h0, abs_zero]
        exact mul_nonneg (by linarith) hR
      · have hcapU := hcap _ (hmem hd hsh)
        calc _ ≤ _ := hb
          _ ≤ R * price := mul_le_mul hcapU (hsqrt _ (hE false)) (Real.sqrt_nonneg _) hR
          _ = price * R := mul_comm _ _
    cases e with
    | none =>
      obtain ⟨Pm, h1, h2⟩ := hpl
      show |scalarClockResponse X.D X.hc X.ht.1 G' 0 (T.plug (.leaf 0))| ≤ price * R
      have hlab : ∀ c, (mark 0 c : Name (JointName j)) ∈ (T.plug (.leaf 0)).labels := by
        intro c
        rw [Spine.plug_labels, h2.support.labels, h1.support.labels]
        cases c <;> simp
      refine close _ (CompactTree.ordered_retime hψmono _ h2.support.ordered) (hlab false)
        (hlab true) ?_ ?_
      · rw [h2.erase keepM (mark_not_side true), h1.erase keepM (mark_not_side false)]
      · intro hd hsh
        exact CompactTree.sharedLevel_mem hd (hlab false) (hlab true) hsh
    | some b =>
      show |scalarClockResponse X.D X.hc X.ht.1 G' 0 (T.plug (.twig (mark 0 b)))| ≤ price * R
      have hlab : ∀ c, (mark 0 c : Name (JointName j)) ∈ (T.plug (.twig (mark 0 b))).labels := by
        intro c
        rw [Spine.plug_labels, hpl.support.labels]
        cases b <;> cases c <;> simp [CompactTree.twig, CompactTree.labels]
      have hord : (T.plug (.twig (mark 0 b))).orderedForks :=
        T.strict_plug_replace (.leaf 0) _ 0 hpl.support.ordered trivial
          (fun p cs h => by cases h)
      refine close _ (CompactTree.ordered_retime hψmono _ hord) (hlab false) (hlab true) ?_ ?_
      · rw [Spine.trim_plug_congr T keepM (.twig (mark 0 b)) (.leaf 0)
          (by rw [trim_twig keepM _ (mark_not_side b), trim_leaf_zero]),
          hpl.erase keepM (mark_not_side (!b))]
      · intro hd hsh
        have hm := CompactTree.sharedLevel_mem hd (hlab false) (hlab true) hsh
        rwa [show (T.plug (.twig (mark 0 b))).forkNodes = (T.plug (.leaf 0)).forkNodes from
          forkNodes_plug_leaf _ _ T] at hm

end SKSharp.Lower.Proofs
