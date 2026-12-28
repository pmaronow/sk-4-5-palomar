module
public import SX.Lower.Statements.Mixed
public import ShortMixedRightRow
public import ShortMixedRelabel
public import ShortMixedCombComparison
public import HeatCubicFluctuationLaw
public import ReplicaMean
public import KScalarSpineFubini
public import KSitesLinearCell
public import SitesCenter

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

private theorem mixed_past_last {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) :
    X.past (e :: s) x (Fin.last s.length) = X.mark s e x := by
  simp [SKSharp.Low.Sample.past, SKSharp.Low.Sample.offsets, SKSharp.Low.Sample.mark]

private theorem mixed_chart_order {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) :
    (List.ofFn (X.past (e :: s) x)).Pairwise (· < ·) ∧
    (∀ q ∈ List.ofFn (X.past (e :: s) x), q ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D) ∧
    X.mark s e x < X.mark (e :: s) false x ∧ X.mark (e :: s) false x < 1 := by
  have hdep : SKSharp.Low.depth (e :: s) ≤ X.d := by
    simpa [SKSharp.Low.depth] using hs
  obtain ⟨hpair, hmem⟩ := hX.strict (e :: s) hdep false x hx
  have hpair' : (List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x]).Pairwise (· < ·) := hpair
  have hmem' : ∀ q ∈ List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x],
      q ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D := hmem
  have hsplit := List.pairwise_append.1 hpair'
  have hlast : X.past (e :: s) x (Fin.last s.length) ∈ List.ofFn (X.past (e :: s) x) := by
    simp only [List.mem_ofFn]
    exact ⟨_, rfl⟩
  have hT : X.mark (e :: s) false x ∈ [X.mark (e :: s) false x] := List.mem_singleton_self _
  have hlt := hsplit.2.2 _ hlast _ hT
  rw [mixed_past_last] at hlt
  refine ⟨hsplit.1, fun q hq => hmem' q (List.mem_append_left _ hq), hlt, ?_⟩
  exact (hmem' (X.mark (e :: s) false x) (List.mem_append_right _ hT)).1.2

private theorem translatedMark_continuous (u : ℝ) :
    Continuous (fun x : ℝ => SKSharp.LowerFork.translatedMark u x) :=
  continuous_projIcc.comp (continuous_id.add continuous_const)

private def mixedSendInv {j : ℕ} : SKSharp.JointName (j + 1) → SKSharp.JointName j ⊕ Bool
  | (none, b) => .inl (none, b)
  | (some i, b) => Fin.lastCases (motive := fun _ => SKSharp.JointName j ⊕ Bool)
      (.inr b) (fun k => .inl (some k, b)) i

private def mixedSend {j : ℕ} : SKSharp.JointName j ⊕ Bool → SKSharp.JointName (j + 1)
  | .inl (k, b) => (k.map Fin.castSucc, b)
  | .inr b => (some (Fin.last j), b)

private def mixedSendEquiv (j : ℕ) : (SKSharp.JointName j ⊕ Bool) ≃ SKSharp.JointName (j + 1) where
  toFun := mixedSend
  invFun := mixedSendInv
  left_inv := by
    rintro (⟨_|i,b⟩|b) <;> simp [mixedSendInv, mixedSend]
  right_inv := by
    rintro ⟨_|i,b⟩
    · simp [mixedSendInv, mixedSend]
    · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [mixedSendInv, mixedSend]

private theorem mixedSendEquiv_symm_last {j : ℕ} (b : Bool) :
    (mixedSendEquiv j).symm (some (Fin.last j), b) = .inr b := by
  apply (mixedSendEquiv j).injective
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem mixedSendEquiv_symm_prev {j : ℕ} (a : SKSharp.JointName j) :
    (mixedSendEquiv j).symm (a.1.map Fin.castSucc, a.2) = .inl a := by
  apply (mixedSendEquiv j).injective
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem mixed_send_past {j : ℕ} (x : SKSharp.JointTimes j) :
    SKSharp.Heat.Placement.renameObservations (SKSharp.Heat.Sites.renameObserved mixedSend)
      (SKSharp.jointAugment (SKSharp.jointPast x.1) x.2) =
        SKSharp.jointPast (Fin.snoc x.1 x.2) := by
  simp only [SKSharp.jointPast, SKSharp.jointAugment,
    SKSharp.Heat.Placement.renameObservations, SKSharp.Heat.Sites.renameObserved,
    mixedSend, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
    List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc, Fin.snoc_last,
    Sum.map_inl]
  rfl

private theorem mixed_past_snoc {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) :
    X.past (e :: s) x = Fin.snoc (X.past s x) (X.mark s e x) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    simp [SKSharp.Low.Sample.past, SKSharp.Low.Sample.offsets, SKSharp.Low.Sample.mark]

private theorem mixed_augTree_rename {j : ℕ} (u : Fin j → Level) (p q : Level) :
    SKSharp.jointTree (Fin.snoc u p, q) =
      (SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName j ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName j ⊕ Bool)) q
        (SKSharp.jointAugment (SKSharp.jointPast u) p)).rename
          (SKSharp.Heat.Sites.renameObserved mixedSend) := by
  rw [SKSharp.Heat.Placement.combTree_rename]
  have hobs : SKSharp.Heat.Placement.renameObservations
      (SKSharp.Heat.Sites.renameObserved mixedSend)
      (SKSharp.jointAugment (SKSharp.jointPast u) p) = SKSharp.jointPast (Fin.snoc u p) := by
    simpa using mixed_send_past (j := j) (x := (u, p))
  rw [hobs]
  simp [SKSharp.jointTree, mixedSend, SKSharp.Heat.Sites.renameObserved]

private theorem mixed_jointTree_names {j : ℕ} (x : SKSharp.JointTimes j) :
    (SKSharp.jointTree x).labels = (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).val := by
  have hlab : (SKSharp.jointTree x).labels =
      ↑((SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
        [(Sum.inl (none, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
          Sum.inl (none, true)]) := by
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_labels, ← Multiset.coe_add]
    rfl
  rw [hlab]
  refine (Multiset.Nodup.ext ?_ (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).nodup).2 ?_
  · rw [Multiset.coe_nodup]
    rw [List.nodup_append']
    refine ⟨?_, ?_, ?_⟩
    · unfold SKSharp.jointPast
      rw [List.nodup_flatMap]
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [List.mem_ofFn] at hz
        obtain ⟨k, rfl⟩ := hz
        simp
      · rw [List.pairwise_ofFn]
        intro i k hik
        have hne : i ≠ k := ne_of_lt hik
        dsimp only [Function.onFun]
        refine List.disjoint_left.2 ?_
        intro a ha hb
        simp at ha hb
        rcases ha with rfl | rfl <;> simp [hne] at hb
    · simp
    · refine List.disjoint_left.2 ?_
      intro a ha hb
      simp [SKSharp.jointPast] at ha hb
      all_goals aesop
  · intro a
    simp only [Finset.mem_val, Multiset.mem_coe]
    rcases a with o | ⟨i, b⟩
    · have hm : (Sum.inl o : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∈
          (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
            [(Sum.inl (none, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
              Sum.inl (none, true)] := by
        rcases o with ⟨_ | i, b⟩ <;> cases b <;> simp [SKSharp.jointPast]
      exact iff_of_true hm (SKSharp.Heat.MarkedNames.active_original ∅ o)
    · have hn : (Sum.inr (i, b) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∉
          SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅ := by
        intro h
        have h' := (SKSharp.Heat.MarkedNames.active_mark ∅ i b).1 h
        simp at h'
      refine ⟨fun h => ?_, fun h => absurd h hn⟩
      exfalso
      simp [SKSharp.jointPast] at h

private theorem active_empty_val (O : Type) [Fintype O] :
    (SKSharp.Heat.MarkedNames.active (O := O) ∅).val =
      (Finset.univ.val : Multiset O).map Sum.inl := by
  simp [SKSharp.Heat.MarkedNames.active, Finset.map_val]

private theorem labels_of_rename {O P : Type} [Fintype O] [Fintype P] (e : O ≃ P)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (h : (T.rename (SKSharp.Heat.Sites.renameObserved e)).labels =
      (SKSharp.Heat.MarkedNames.active (O := P) ∅).val) :
    T.labels = (SKSharp.Heat.MarkedNames.active (O := O) ∅).val := by
  rw [SKSharp.Heat.CompactTree.rename_labels] at h
  have h2 := congrArg (Multiset.map (SKSharp.Heat.Sites.renameObserved e.symm)) h
  have hid : SKSharp.Heat.Sites.renameObserved e.symm ∘ SKSharp.Heat.Sites.renameObserved e = id := by
    funext z
    cases z <;> simp [SKSharp.Heat.Sites.renameObserved]
  rw [Multiset.map_map, hid, Multiset.map_id] at h2
  rw [h2, active_empty_val, active_empty_val, Multiset.map_map]
  have hc : SKSharp.Heat.Sites.renameObserved e.symm ∘ (Sum.inl : P → SKSharp.Heat.MarkedNames.Name P) =
      Sum.inl ∘ e.symm := rfl
  rw [hc, ← Multiset.map_map]
  have hu := congrArg Finset.val (Finset.map_univ_equiv e.symm)
  rw [Finset.map_val] at hu
  simp only [Equiv.coe_toEmbedding] at hu
  rw [hu]

private theorem centered_mean_zero (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, centeredOverlap D q z ∂replicaLaw D q) = 0 := by
  have hP : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hm := measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)
  have hO : Integrable (fun z : SKUpper.ForkSample D => overlap D.N z.2.1 z.2.2) (replicaLaw D q) :=
    Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable 1
      (.of_forall fun z => abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
  have hOmean : (∫ z : SKUpper.ForkSample D, overlap D.N z.2.1 z.2.2 ∂replicaLaw D q) =
      expectedSelfOverlap D q :=
    SKSharp.TwoCopy.integral_replicaOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' ht q
  change (∫ z : SKUpper.ForkSample D, overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q ∂replicaLaw D q) = 0
  rw [integral_sub hO (integrable_const _), hOmean, integral_const, probReal_univ, one_smul, sub_self]

private theorem fluct_mean (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    {P : Type} [Fintype P] (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name P))
    (ho : T.orderedForks) {A : Finset ℕ} {i : ℕ}
    (hT : T.labels = (SKSharp.Heat.MarkedNames.active (O := P) A).val) (hi : i ∈ A)
    (hs : ¬ T.shareLeaf (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true)) :
    T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s
      (fun z => SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true))) = 0 := by
  have h := SKSharp.Heat.Sites.fluctuationTest_read D hn hN hρ clock hν T ho hT hi id rfl
  simp only [hs, ↓reduceIte, id] at h
  rw [centered_mean_zero D hρ.1 _] at h
  have hf : (fun z => SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true)))
      = (fun z => SKSharp.Heat.Sites.markedFluctuation D i T z) :=
    funext fun z => by simp [SKSharp.Heat.Sites.markedFluctuation, hs]
  rw [hf]
  exact h

private theorem observedCharge_affine (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    {P : Type} [Fintype P] (H : (P → Configuration D.N) → ℝ) (k c : ℝ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name P))
    (ho : T.orderedForks) {A : Finset ℕ} {i : ℕ}
    (hT : T.labels = (SKSharp.Heat.MarkedNames.active (O := P) A).val) (hi : i ∈ A) :
    SKSharp.Heat.Sites.observedCharge D hρ.1 (fun z => k * (H z + c)) i T =
      k * SKSharp.Heat.Sites.observedCharge D hρ.1 H i T := by
  by_cases hs : T.shareLeaf (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true)
  · simp [SKSharp.Heat.Sites.observedCharge, hs]
  · unfold SKSharp.Heat.Sites.observedCharge
    simp only [hs, ↓reduceIte]
    unfold SKSharp.Heat.Sites.response
    have hmean := fluct_mean D hn hN hρ clock hν T ho hT hi hs
    have hz := SKSharp.Heat.Sites.zero_shift D.profile.val (SKSharp.Thermal.trialCompleted D hρ.1) D.s T
      (fun z => H (SKSharp.Heat.Sites.old z))
      (fun z => SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true)))
      (-c) 0 hmean
    have h1 : (fun z => (SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true))) *
          (k * (H (SKSharp.Heat.Sites.old z) + c))) =
        fun z => k * ((H (SKSharp.Heat.Sites.old z) - -c) * (SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true)))) := by
      funext z
      ring
    have h2 : (fun z => (SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true))) *
          H (SKSharp.Heat.Sites.old z)) =
        fun z => (H (SKSharp.Heat.Sites.old z) - 0) * (SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D
        (T.sharedLevel (SKSharp.Heat.MarkedNames.mark i false) (SKSharp.Heat.MarkedNames.mark i true))) := by
      funext z
      ring
    rw [h1, SKSharp.Heat.CompactTree.namedEval_const_mul, h2, hz]

private theorem pair_nodup {O : Type} [Fintype O]
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (hL : T.labels = (SKSharp.Heat.MarkedNames.active (O := O) ∅).val) :
    ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0 ++ SKSharp.Heat.MarkedNames.marks (O := O) 1) :
      Multiset (SKSharp.Heat.MarkedNames.Name O)) + T.labels).Nodup := by
  let V : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O) :=
    .leaf ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0) : Multiset _) + T.labels)
  have hV := SKSharp.Heat.Sites.markedTree_insert_labels T V hL rfl
  let W : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O) :=
    .leaf ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 1) : Multiset _) + V.labels)
  have hW := SKSharp.Heat.Sites.markedTree_insert_second_labels V W (by norm_num : (0:ℕ) ≠ 1) hV rfl
  have hEq : ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0 ++ SKSharp.Heat.MarkedNames.marks (O := O) 1) :
      Multiset (SKSharp.Heat.MarkedNames.Name O)) + T.labels) = W.labels := by
    change _ = (↑(SKSharp.Heat.MarkedNames.marks (O := O) 1) : Multiset _) +
      ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0) : Multiset _) + T.labels)
    rw [← Multiset.coe_add]
    ac_rfl
  rw [hEq, hW]
  exact (SKSharp.Heat.MarkedNames.active _).nodup

private theorem second_rename {O P : Type} [Fintype O] [Fintype P] (D : Trial) {n : ℕ}
    (hn : 0 < n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (mass : VarianceClockMassTransport D)
    (e : O ≃ P) (H : (O → Configuration D.N) → ℝ) (k c : ℝ) (a b : O) (hab : a ≠ b)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O)) (hT : T.orderedForks)
    (hT' : (T.rename (SKSharp.Heat.Sites.renameObserved e)).orderedForks)
    (hL' : (T.rename (SKSharp.Heat.Sites.renameObserved e)).labels =
      (SKSharp.Heat.MarkedNames.active (O := P) ∅).val) (v : SKSharp.Heat.ClockLevel) :
    SKSharp.Heat.Sites.linearResponseSecond D hρ.1 (SKSharp.Heat.CompactRow.ofTrial D hn hρ clock)
      (fun z => k * (H z + c)) a b T 0 1 v =
    k * SKSharp.Heat.Sites.linearResponseSecond D hρ.1 (SKSharp.Heat.CompactRow.ofTrial D hn hρ clock)
      (fun w : P → Configuration D.N => H (w ∘ e)) (e a) (e b)
      (T.rename (SKSharp.Heat.Sites.renameObserved e)) 0 1 v := by
  have hν : ∀ q, freeMeasure D {q} = 0 := fun q =>
    SKSharp.Heat.Placement.trialFree_atomless D
      (SKSharp.Heat.CompactRow.trialVarianceClock_properties D clock).2.1 mass q
  have hL := labels_of_rename e T hL'
  rw [SKSharp.Heat.Sites.linearResponseSecond_stampedRun D hn hN hρ clock _ a b hab 0 1
      (by norm_num) T hT hL v,
    SKSharp.Heat.Sites.linearResponseSecond_stampedRun D hn hN hρ clock _ (e a) (e b)
      (e.injective.ne hab) 0 1 (by norm_num) _ hT' hL' v,
    SKSharp.Heat.Sites.mixedRowCharge_run_eq_normalized D hρ.1 _ a b 0 1 {0} T hT v,
    SKSharp.Heat.Sites.mixedRowCharge_run_eq_normalized D hρ.1 _ (e a) (e b) 0 1 {0} _ hT' v,
    SKSharp.Heat.Sites.normalizedMixedRun_rename D hρ.1 H e e.injective a b 0 1 {0} T hT
      (pair_nodup T hL) v]
  unfold SKSharp.Heat.Sites.normalizedMixedRun
  rw [mul_left_comm k]
  congr 1
  rw [← SKSharp.Heat.CompactTree.run_mulConst]
  apply T.run_congr_support _ ∅ measure_empty 0 _ hT
  intro U hU
  let V : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O) :=
    .leaf ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0) : Multiset _) + T.labels)
  have hV := SKSharp.Heat.Sites.markedTree_insert_labels T V hL rfl
  have hUL := SKSharp.Heat.Sites.markedTree_insert_second_labels V U (by norm_num : (0:ℕ) ≠ 1) hV (by
    rw [hU.2.2.1]
    change ((Multiset.ofList (SKSharp.Heat.MarkedNames.marks (O := O) 0 ++
        SKSharp.Heat.MarkedNames.marks (O := O) 1)) + T.labels) =
      (↑(SKSharp.Heat.MarkedNames.marks (O := O) 1) : Multiset _) +
        ((↑(SKSharp.Heat.MarkedNames.marks (O := O) 0) : Multiset _) + T.labels)
    rw [← Multiset.coe_add]
    ac_rfl)
  rw [SKSharp.Heat.Sites.productMoment_one_eq_observedCharge,
    SKSharp.Heat.Sites.productMoment_one_eq_observedCharge,
    observedCharge_affine D hn hN hρ clock hν H k c U hU.1 hUL (by simp)]
  ring

private theorem mixed_slope_parts {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (hW : SKSharp.WeakSplitIntegralStatement)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) :
    ContinuousOn (X.slope s e) X.region ∧ ∀ x ∈ X.region,
      Tendsto (SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
          (SKSharp.jointPast (X.past (e :: s) x)) 0 1)
        (𝓝[>] (X.mark s e x)) (𝓝 (X.slope s e x)) := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hN; have := X.hn; omega
  obtain ⟨A, Z, _, hZ, hUZ, _⟩ := hW X.D (X.n - 1) hn hN X.ht X.hc X.mass s.length
  have memV : ∀ x ∈ X.region, ∀ v : Level, X.mark s e x ≤ v → v < 1 →
      (X.past (e :: s) x, v) ∈ SKSharp.jointContinuation X.D s.length (· ≤ ·) := by
    intro x hx v hv hv1
    obtain ⟨hp, hm, -, -⟩ := mixed_chart_order X hX s hs e x hx
    refine ⟨hp.imp fun h => h.le, hm, ?_, hv1⟩
    show X.past (e :: s) x (Fin.last s.length) ≤ v
    rw [mixed_past_last]
    exact hv
  have memU : ∀ x ∈ X.region, ∀ v : Level, X.mark s e x < v → v < 1 →
      (X.past (e :: s) x, v) ∈ SKSharp.jointContinuation X.D s.length (· < ·) := by
    intro x hx v hv hv1
    obtain ⟨hp, hm, -, -⟩ := mixed_chart_order X hX s hs e x hx
    refine ⟨hp, hm, ?_, hv1⟩
    show X.past (e :: s) x (Fin.last s.length) ≤ v
    rw [mixed_past_last]
    exact hv.le
  have hφ : ContinuousOn (fun x => ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x)) X.region := by
    refine ((continuousOn_pi.2 fun i => (translatedMark_continuous _).continuousOn).prodMk
      (translatedMark_continuous _).continuousOn).prodMk
      (continuousOn_pi.2 fun G => hX.continuous (e :: s) (by simpa [SKSharp.Low.depth] using hs) G)
  have hF : ContinuousOn (fun x => Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x)) X.region := by
    refine hZ.comp hφ (fun x hx => ?_)
    obtain ⟨-, -, hT, hT1⟩ := mixed_chart_order X hX s hs e x hx
    exact Set.mk_mem_prod (memV x hx (X.mark s e x) le_rfl (lt_trans hT hT1)) (Set.mem_univ _)
  have hkey : ∀ x ∈ X.region,
      X.slope s e x = Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x) ∧
      Tendsto (SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
          (SKSharp.jointPast (X.past (e :: s) x)) 0 1)
        (𝓝[>] (X.mark s e x)) (𝓝 (Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))) := by
    intro x hx
    obtain ⟨-, -, hT, hT1⟩ := mixed_chart_order X hX s hs e x hx
    have hNhd : (𝓝[>] (X.mark s e x)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hT⟩
    have h2 : ∀ᶠ v : Level in 𝓝 (X.mark s e x), v < X.mark (e :: s) false x := by
      have h := (continuous_subtype_val.tendsto (X.mark s e x)).eventually
        (gt_mem_nhds (Subtype.coe_lt_coe.2 hT))
      exact h.mono fun v hv => Subtype.coe_lt_coe.1 hv
    have h1 : ∀ᶠ v : Level in 𝓝[>] (X.mark s e x), X.mark s e x < v := self_mem_nhdsWithin
    have h3 : ∀ᶠ v : Level in 𝓝[>] (X.mark s e x), v < X.mark (e :: s) false x :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds h2
    have hev := h1.and h3
    have hZv : ∀ v : Level, X.mark s e x < v → v < X.mark (e :: s) false x →
        Z ((X.past (e :: s) x, v), X.test (e :: s) x) =
          SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
            (SKSharp.jointPast (X.past (e :: s) x)) 0 1 v := by
      intro v hv hv'
      have hv1 : v < 1 := lt_trans hv' hT1
      have hlt' : X.past (e :: s) x (Fin.last s.length) < v := by
        rw [mixed_past_last]
        exact hv
      exact (hUZ _ (memU x hx v hv hv1) hlt' _ (hX.ignore (e :: s) x) 0 1 (by norm_num)).2
    have hcont : Continuous (fun v : Level => ((X.past (e :: s) x, v), X.test (e :: s) x)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hfinal : Tendsto
        (fun v : Level => Z ((X.past (e :: s) x, v), X.test (e :: s) x))
        (𝓝[>] (X.mark s e x))
        (𝓝 (Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))) := by
      refine (hZ.continuousWithinAt (Set.mk_mem_prod
        (memV x hx (X.mark s e x) le_rfl (lt_trans hT hT1)) (Set.mem_univ _))).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hcont.tendsto (X.mark s e x)).mono_left nhdsWithin_le_nhds
      · exact hev.mono fun v hv => Set.mk_mem_prod
          (memV x hx v hv.1.le (lt_trans hv.2 hT1)) (Set.mem_univ _)
    have hcongr : (fun v : Level => Z ((X.past (e :: s) x, v), X.test (e :: s) x)) =ᶠ[
        𝓝[>] (X.mark s e x)]
        (fun v => SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
          (SKSharp.jointPast (X.past (e :: s) x)) 0 1 v) :=
      hev.mono fun v hv => hZv v hv.1 hv.2
    have hTend := Tendsto.congr' hcongr hfinal
    refine ⟨?_, hTend⟩
    simpa [SKSharp.Low.Sample.slope, SKSharp.jointSlope] using hTend.limUnder_eq
  refine ⟨hF.congr fun x hx => (hkey x hx).1, fun x hx => ?_⟩
  rw [(hkey x hx).1]
  exact (hkey x hx).2

private theorem mixed_second_eq {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) (v : Level) (hv : X.mark s e x < v) :
    SKSharp.jointSecond X.D X.ht.1 X.Q (X.mixJ s e x) (SKSharp.Low.mixMoving s false)
        (SKSharp.Low.mixMoving s true)
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x)) 0 1 v =
      X.width s * SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
        (SKSharp.jointPast (X.past (e :: s) x)) 0 1 v := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hN; have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hw : X.width s ≠ 0 := by
    cases s with
    | nil => exact hr.ne'
    | cons b t =>
      simp only [SKSharp.Low.Sample.width, SKSharp.LowerFork.width]
      positivity
  let E := mixedSendEquiv s.length
  let F := X.extend s e x (X.test s x)
  let avg := X.average s e x F
  let H : (SKSharp.Low.MixOld s → Configuration X.D.N) → ℝ := fun z => F (z ∘ E.symm) - avg
  have hJ : X.mixJ s e x = fun z => X.width s * (H z + avg) := by
    funext z
    simp only [H, F, sub_add_cancel]
    unfold SKSharp.Low.Sample.mixJ SKSharp.Heat.Sites.augmentedMixedTest SKSharp.Low.Sample.mixG
      SKSharp.Heat.centeredDrawOverlap SKSharp.Low.Sample.extend SKSharp.Low.Sample.prev
    simp only [E, Function.comp_apply, mixedSendEquiv_symm_last, mixedSendEquiv_symm_prev]
    field_simp
    rw [mul_comm]
    rfl
  have hG : X.test (e :: s) x = fun w => H (w ∘ E) := by
    funext w
    simp only [H]
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rfl

  have hdep : SKSharp.Low.depth s ≤ X.d := by
    show s.length - 1 ≤ X.d
    omega
  obtain ⟨hpair, hmem⟩ := hX.strict s hdep e x hx
  have hpair' : (List.ofFn (X.past s x) ++ [X.mark s e x]).Pairwise (· < ·) := hpair
  have hmem' : ∀ q ∈ List.ofFn (X.past s x) ++ [X.mark s e x],
      q ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D := hmem
  have hclk : (SKSharp.jointPast (X.past s x)).map Prod.fst = List.ofFn (X.past s x) := by
    simp [SKSharp.jointPast, List.map_ofFn]
    rfl
  have hbase : SKSharp.Heat.Placement.StrictAt 0
      (SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName s.length ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName s.length ⊕ Bool)) (X.mark s e x)
        (SKSharp.Heat.Placement.renameObservations
          (SKSharp.Heat.Sites.renameObserved (SKSharp.jointInclusion (SKSharp.JointName s.length)))
          (SKSharp.jointPast (X.past s x)))) := by
    rw [SKSharp.Heat.Placement.comb_order, SKSharp.Heat.Placement.renameObservations_clocks, hclk,
      List.pairwise_cons]
    exact ⟨fun y hy => (hmem' y hy).1.1, hpair'⟩
  have hS := SKSharp.Heat.Sites.augmentedComb_strict _ _
    (Sum.inl (Sum.inr false : SKSharp.JointName s.length ⊕ Bool))
    (Sum.inl (Sum.inr true : SKSharp.JointName s.length ⊕ Bool)) _ hbase hv
  have hTree : (SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName s.length ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName s.length ⊕ Bool)) v
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x))).rename
          (SKSharp.Heat.Sites.renameObserved E) =
      SKSharp.Heat.Placement.combTree (Sum.inl (none, false)) (Sum.inl (none, true)) v
        (SKSharp.jointPast (X.past (e :: s) x)) := by
    rw [mixed_past_snoc]
    exact (mixed_augTree_rename _ _ _).symm
  have hS' : SKSharp.Heat.Placement.StrictAt 0 ((SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName s.length ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName s.length ⊕ Bool)) v
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x))).rename
          (SKSharp.Heat.Sites.renameObserved E)) := by
    rw [SKSharp.Heat.Placement.combTree_rename, SKSharp.Heat.Placement.comb_order,
      SKSharp.Heat.Placement.renameObservations_clocks, ← SKSharp.Heat.Placement.comb_order]
    exact hS
  have hL' : ((SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName s.length ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName s.length ⊕ Bool)) v
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x))).rename
          (SKSharp.Heat.Sites.renameObserved E)).labels =
      (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName (s.length + 1)) ∅).val := by
    rw [hTree]
    exact mixed_jointTree_names (X.past (e :: s) x, v)
  have key := second_rename X.D hn hN X.ht X.hc X.mass E H (X.width s) avg
    (Sum.inl (none, false)) (Sum.inl (none, true)) (by simp)
    (SKSharp.Heat.Placement.combTree
        (Sum.inl (Sum.inl (none, false) : SKSharp.JointName s.length ⊕ Bool))
        (Sum.inl (Sum.inl (none, true) : SKSharp.JointName s.length ⊕ Bool)) v
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x))) hS.2 hS'.2 hL' v
  rw [hTree] at key
  unfold SKSharp.jointSecond
  rw [hJ, hG, mul_left_comm]
  congr 1

public theorem MixedSlope : SKSharp.Low.MixedSlopeStatement := by
  intro _hPhys _hSplit hWeak P X hX s hs e
  obtain ⟨hCont, hTend⟩ := mixed_slope_parts X hX hWeak s hs e
  have hRegion : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hAEM : AEStronglyMeasurable (X.slope s e) X.χ := by
    rw [SKSharp.Low.Sample.χ, ← Measure.restrict_eq_self_of_ae_mem (ae_restrict_mem hRegion)]
    exact hCont.aestronglyMeasurable hRegion
  refine ⟨hAEM, ?_⟩
  intro x hx
  obtain ⟨-, -, hT1, -⟩ := mixed_chart_order X hX s hs e x hx
  have : (𝓝[>] (X.mark s e x)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hT1⟩
  have hL : Tendsto (SKSharp.jointSecond X.D X.ht.1 X.Q (X.mixJ s e x) (SKSharp.Low.mixMoving s false)
        (SKSharp.Low.mixMoving s true)
        (SKSharp.jointAugment (SKSharp.jointPast (X.past s x)) (X.mark s e x)) 0 1)
      (𝓝[>] (X.mark s e x)) (𝓝 (X.width s * X.slope s e x)) := by
    refine ((hTend x hx).const_mul (X.width s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (mixed_second_eq X hX s hs e x hx v hv).symm
  exact hL.limUnder_eq

end SKSharp.Lower.Proofs
