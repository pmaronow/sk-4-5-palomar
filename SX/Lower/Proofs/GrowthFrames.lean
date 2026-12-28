module
public import SX.Lower.Statements.Growth
public import HeatPairTrialMarginal
public import PlacementComb
public import PlacementCombFrame

@[expose] public section

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

section Comb

variable {X : Type}

private def names (x y : X) (b : List (SKSharp.Heat.ClockLevel × X × X)) : List X :=
  (b.flatMap fun w => [w.2.1, w.2.2]) ++ [x, y]

private theorem names_cons (x y : X) (q : SKSharp.Heat.ClockLevel) (c d : X)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) :
    names x y ((q, c, d) :: b) = c :: d :: names x y b := by
  simp [names]

private theorem labels_eq (x y : X) (p : SKSharp.Heat.ClockLevel)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) :
    (SKSharp.Heat.Placement.combTree x y p b).labels = (names x y b : Multiset X) := by
  have h2 : (x ::ₘ y ::ₘ 0 : Multiset X) = (([x, y] : List X) : Multiset X) := rfl
  rw [SKSharp.Heat.Placement.comb_labels, h2]
  simp only [names, Multiset.coe_add]

private theorem mem_labels (x y : X) (p : SKSharp.Heat.ClockLevel)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) (z : X) :
    z ∈ (SKSharp.Heat.Placement.combTree x y p b).labels ↔ z ∈ names x y b := by
  rw [labels_eq, Multiset.mem_coe]

private theorem nodup_head (x y : X) (q : SKSharp.Heat.ClockLevel) (c d : X)
    (b : List (SKSharp.Heat.ClockLevel × X × X))
    (h : (names x y ((q, c, d) :: b)).Nodup) :
    c ≠ d ∧ c ∉ names x y b ∧ d ∉ names x y b ∧ (names x y b).Nodup := by
  rw [names_cons] at h
  obtain ⟨hcd, h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd, h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self), fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem mem_names_of_mem (x y : X) (q : SKSharp.Heat.ClockLevel) (c d : X)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) (h : (q, c, d) ∈ b) :
    c ∈ names x y b ∧ d ∈ names x y b := by
  have hc : c ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  have hd : d ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  exact ⟨List.mem_append_left _ hc, List.mem_append_left _ hd⟩

private theorem sharedLevel_base (x y : X) (p : SKSharp.Heat.ClockLevel) :
    ∀ (b : List (SKSharp.Heat.ClockLevel × X × X)), (names x y b).Nodup →
      (SKSharp.Heat.Placement.combTree x y p b).sharedLevel x y = p := by
  intro b
  induction b with
  | nil =>
    intro hnd
    have hxy : x ≠ y := by
      intro e
      subst e
      simp [names] at hnd
    simp [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.sharedLevel, SKSharp.Heat.CompactTree.sharedLevelForest,
      SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels, hxy, Ne.symm hxy]
  | cons z b ih =>
    intro hnd
    obtain ⟨q, c, d⟩ := z
    obtain ⟨hcd, hc, hd, hN⟩ := nodup_head x y q c d b hnd
    have hx : x ∈ names x y b := by simp [names]
    have hy : y ∈ names x y b := by simp [names]
    have hxc : x ≠ c := fun e => hc (e ▸ hx)
    have hyc : y ≠ c := fun e => hc (e ▸ hy)
    have hxd : x ≠ d := fun e => hd (e ▸ hx)
    have hyd : y ≠ d := fun e => hd (e ▸ hy)
    have hI := ih hN
    rw [SKSharp.Heat.Placement.comb_cons]
    simp [SKSharp.Heat.CompactTree.sharedLevel, SKSharp.Heat.CompactTree.sharedLevelForest,
      SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels, mem_labels, hI, hx, hy,
      hxc, hyc, hxd, hyd]

private theorem sharedLevel_mem (x y : X) (p : SKSharp.Heat.ClockLevel) :
    ∀ (b : List (SKSharp.Heat.ClockLevel × X × X)) (q : SKSharp.Heat.ClockLevel) (c d : X),
      (q, c, d) ∈ b → (names x y b).Nodup →
      (SKSharp.Heat.Placement.combTree x y p b).sharedLevel c d = q := by
  intro b
  induction b with
  | nil => intro q c d h; simp at h
  | cons z b ih =>
    intro q c d hm hnd
    obtain ⟨q', c', d'⟩ := z
    obtain ⟨hcd', hc', hd', hN⟩ := nodup_head x y q' c' d' b hnd
    rw [SKSharp.Heat.Placement.comb_cons]
    rcases List.mem_cons.mp hm with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [SKSharp.Heat.CompactTree.sharedLevel, SKSharp.Heat.CompactTree.sharedLevelForest,
        SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels, mem_labels, hc', hd',
        hcd', Ne.symm hcd']
    · obtain ⟨hcN, hdN⟩ := mem_names_of_mem x y q c d b h
      have hcc : c ≠ c' := fun e => hc' (e ▸ hcN)
      have hcd2 : c ≠ d' := fun e => hd' (e ▸ hcN)
      have hdc : d ≠ c' := fun e => hc' (e ▸ hdN)
      have hdd : d ≠ d' := fun e => hd' (e ▸ hdN)
      have hI := ih q c d h hN
      simp [SKSharp.Heat.CompactTree.sharedLevel, SKSharp.Heat.CompactTree.sharedLevelForest,
        SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels, mem_labels, hI, hcN, hdN,
        hcc, hcd2, hdc, hdd]

private theorem not_shareLeaf_comb (x y : X) (p : SKSharp.Heat.ClockLevel) :
    ∀ (b : List (SKSharp.Heat.ClockLevel × X × X)) (a c : X), a ≠ c →
      ¬ (SKSharp.Heat.Placement.combTree x y p b).shareLeaf a c := by
  intro b
  induction b with
  | nil =>
    intro a c hac h
    simp only [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.shareLeaf, SKSharp.Heat.CompactTree.shareLeafForest,
      SKSharp.Heat.CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
  | cons z b ih =>
    intro a c hac h
    obtain ⟨q, c', d'⟩ := z
    rw [SKSharp.Heat.Placement.comb_cons] at h
    simp only [SKSharp.Heat.CompactTree.shareLeaf, SKSharp.Heat.CompactTree.shareLeafForest,
      SKSharp.Heat.CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
    · exact ih a c hac h3

end Comb

private theorem joint_nodup {j : ℕ} (x : SKSharp.JointTimes j)
    (hnd : (SKSharp.jointTree x).labels.Nodup) :
    (names (Sum.inl (none, false)) (Sum.inl (none, true)) (SKSharp.jointPast x.1)).Nodup := by
  have h := hnd
  unfold SKSharp.jointTree at h
  rw [labels_eq, Multiset.coe_nodup] at h
  exact h

private theorem joint_cut_share {j : ℕ} (x : SKSharp.JointTimes j)
    (hnd : (SKSharp.jointTree x).labels.Nodup) (i : Fin j) :
    (SKSharp.jointTree x).sharedLevel (Sum.inl (some i, false)) (Sum.inl (some i, true)) =
      x.1 i := by
  unfold SKSharp.jointTree
  refine sharedLevel_mem _ _ _ _ _ _ _ ?_ (joint_nodup x hnd)
  simp [SKSharp.jointPast]

private theorem joint_base_share {j : ℕ} (x : SKSharp.JointTimes j)
    (hnd : (SKSharp.jointTree x).labels.Nodup) :
    (SKSharp.jointTree x).sharedLevel (Sum.inl (none, false)) (Sum.inl (none, true)) = x.2 := by
  unfold SKSharp.jointTree
  exact sharedLevel_base _ _ _ _ (joint_nodup x hnd)

private theorem joint_not_share {j : ℕ} (x : SKSharp.JointTimes j) (a c : SKSharp.JointName j ⊕ (ℕ × Bool))
    (hac : a ≠ c) : ¬ (SKSharp.jointTree x).shareLeaf a c :=
  not_shareLeaf_comb _ _ _ _ _ _ hac

private theorem joint_fork_iff {j : ℕ} (x : SKSharp.JointTimes j) (q : SKSharp.Heat.ClockLevel) :
    q ∈ (SKSharp.jointTree x).forkNodes ↔ (∃ i, x.1 i = q) ∨ x.2 = q := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_forks]
  simp [SKSharp.jointPast, eq_comm]

private theorem joint_size {j : ℕ} (x : SKSharp.JointTimes j) :
    (SKSharp.jointTree x).size = 3 * j + 3 := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_size]
  simp [SKSharp.jointPast]

section Bridge

open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Thermal CompactShape

private theorem namedEval_bridge {Z : Type} (D : Trial) (ht : 0 < D.ρ) (T : CompactTree Z)
    (ho : T.orderedForks) (M : Finset Z) {x y : Z} (hx : x ∈ M) (hy : y ∈ M)
    (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (w x, w y)) =
      namedTrialEndpoint D ht M (fun a => F (readAssignment a x, readAssignment a y)) T := by
  unfold CompactTree.namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

end Bridge

section Pair

open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

private theorem jointExpect_pair {n j : ℕ} (D : Trial) (hn : 0 < n) (hN : D.N = n + 1)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name (SKSharp.JointName j))) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (a b : SKSharp.JointName j) (hab : a ≠ b)
    (ha : (Sum.inl a : Name (SKSharp.JointName j)) ∈ T.labels)
    (hb : (Sum.inl b : Name (SKSharp.JointName j)) ∈ T.labels)
    (hs : ¬ T.shareLeaf (Sum.inl a) (Sum.inl b)) (F : SKSharp.Path.PairSpin D → ℝ) :
    SKSharp.jointExpect D ht.1 T (fun v => F (v a, v b)) =
      ∫ ω, F ω.2 ∂replicaLaw D (T.sharedLevel (Sum.inl a) (Sum.inl b)) := by
  have hp := trialNamedEndpoint_pair D hn hN ht hc hν T ho hd (Sum.inl_injective.ne hab) ha hb hs F
  dsimp only at hp
  refine Eq.trans ?_ hp
  exact namedEval_bridge D ht.1 T ho _ (by simp) (by simp) F

end Pair

private theorem moment_stage (D : SKUpper.Trial) (p : SKUpper.Level) (w R : ℝ) (g : ℕ)
    (hw : 0 < w) (hR : w ≤ R)
    (h : SKSharp.Path.replicaMoment D p w 8 ≤ ((2:ℝ)^g * (8:ℝ)^7)^8) :
    SKSharp.Path.replicaMoment D p 1 8 ≤ ((2:ℝ)^g * 8^7 * R)^8 := by
  rw [SKSharp.Energy.replicaMoment_scale D p hw 8]
  have hM : 0 ≤ SKSharp.Path.replicaMoment D p w 8 := by
    unfold SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hR8 : w ^ 8 ≤ R ^ 8 := pow_le_pow_left₀ hw.le hR 8
  have hR0 : 0 ≤ R ^ 8 := pow_nonneg (hw.le.trans hR) 8
  calc w ^ 8 * SKSharp.Path.replicaMoment D p w 8
      ≤ R ^ 8 * ((2:ℝ)^g * 8^7)^8 := mul_le_mul hR8 (le_trans h (le_of_eq (by ring))) hM hR0
    _ = ((2:ℝ)^g * 8^7 * R)^8 := by ring

private theorem stage_pos {r : ℝ} {d D : ℕ} {u W η : ℝ} (h : SKSharp.Sides.Stage r d u W)
    (hr : 0 < r) (hf : SKSharp.Sides.Fits r D η) (hd : d ≤ D) : 0 < W :=
  lt_of_lt_of_le hr (h.admissible hr ⟨hf.1, fun i hi => hf.2 i (hi.trans hd)⟩).1

open SKSharp.LowerFork SKSharp.Heat.MarkedNames

public theorem GrowthFrames : SKSharp.Low.GrowthFramesStatement := by
  intro norm strict P g X geo charts
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos hn0
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
  have hν := (norm X.D _ hn hN X.ht X.hc X.mass).2.2.1
  have hm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  have hfits := geo.fits
  intro s hs e
  have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
  have hstage := charts.stages s hdep
  have hjoint : ∀ z ∈ X.region,
      (SKSharp.jointTree (X.times s e z)).orderedForks ∧
      (SKSharp.jointTree (X.times s e z)).occupied ∧
      (SKSharp.jointTree (X.times s e z)).labels = (Heat.Sites.emptyNames (SKSharp.JointName s.length)).val ∧
      (SKSharp.jointTree (X.times s e z)).labels.Nodup ∧
      (∀ q ∈ (SKSharp.jointTree (X.times s e z)).forkNodes, q ∈ freeSupport X.D) := by
    intro z hz
    have hS := strict X.D (X.n - 1) hn hN X.ht X.hc X.mass s.length 3 (Finset.range 4)
      (le_refl 3) (by simp) (X.times s e z) (charts.strict s hdep e z hz) (fun _ => 0)
      (X.atSize (X.n - 1 + 1) s z) (X.test s z) (charts.cast s z).1 (charts.cast s z).2
      (charts.ignore s z)
    refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, hS.2.2.2.1⟩
    rw [hS.2.2.1]
    exact (Heat.Sites.emptyNames _).nodup
  have hcut : ∀ z ∈ X.region, ∀ j,
      X.cutLevel s e j z ∈ (SKSharp.jointTree (X.times s e z)).forkNodes := by
    intro z _ j
    rw [joint_fork_iff (X.times s e z)]
    cases j with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩
  refine ⟨⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_⟩
  · cases j with
    | none => exact translatedMark_measurable _
    | some i => exact translatedMark_measurable _
  · simp
  · filter_upwards [ae_restrict_mem hm] with z hz
    intro j
    exact (hjoint z hz).2.2.2.2 _ (hcut z hz j)
  · filter_upwards [ae_restrict_mem hm] with z hz
    intro j
    cases j with
    | none =>
      have hb := geo.localMoment (SKSharp.Low.depth s) hdep (X.offset s e) (X.width s)
        (hstage.2 e) z hz 8 (by norm_num)
      exact moment_stage X.D (X.cutLevel s e none z) (X.width s)
        (X.r * SKSharp.Sides.price (SKSharp.Low.depth s) 16) g
        (stage_pos (hstage.2 e) hr hfits hdep) (SKSharp.Sides.Stage.top (hstage.2 e) hr)
        (by exact_mod_cast hb)
    | some i =>
      have hb := geo.localMoment (SKSharp.Low.depth s) hdep (X.offsets s i) (X.widths s i)
        (hstage.1 i) z hz 8 (by norm_num)
      exact moment_stage X.D (X.cutLevel s e (some i) z) (X.widths s i)
        (X.r * SKSharp.Sides.price (SKSharp.Low.depth s) 16) g
        (stage_pos (hstage.1 i) hr hfits hdep) (SKSharp.Sides.Stage.top (hstage.1 i) hr)
        (by exact_mod_cast hb)
  · filter_upwards [ae_restrict_mem hm] with z hz
    obtain ⟨ho, hocc, hlab, hnd, -⟩ := hjoint z hz
    refine ⟨hlab, ho, hocc, (joint_size (X.times s e z)).le, ?_, ?_⟩
    · intro q hq
      rcases (joint_fork_iff (X.times s e z) q).mp hq with ⟨i, rfl⟩ | rfl
      · exact ⟨some i, rfl⟩
      · exact ⟨none, rfl⟩
    · intro j
      cases j with
      | none =>
        have hne : ((none, false) : SKSharp.JointName s.length) ≠ (none, true) := by simp
        exact ⟨joint_not_share _ _ _ (Sum.inl_injective.ne hne),
          joint_base_share _ hnd⟩
      | some i =>
        have hne : ((some i, false) : SKSharp.JointName s.length) ≠ (some i, true) := by simp
        exact ⟨joint_not_share _ _ _ (Sum.inl_injective.ne hne),
          joint_cut_share _ hnd i⟩
  · intro x hx i a ha2
    obtain ⟨ho, -, hlab, hnd, -⟩ := hjoint x hx
    have hmA : (Sum.inl (some i, false) : Name (SKSharp.JointName s.length)) ∈
        (SKSharp.jointTree (X.times s e x)).labels := by
      rw [hlab]; exact active_original ∅ _
    have hmB : (Sum.inl (some i, true) : Name (SKSharp.JointName s.length)) ∈
        (SKSharp.jointTree (X.times s e x)).labels := by
      rw [hlab]; exact active_original ∅ _
    have hne : ((some i, false) : SKSharp.JointName s.length) ≠ (some i, true) := by simp
    have key := jointExpect_pair X.D hn hN X.ht X.hc hν (SKSharp.jointTree (X.times s e x)) ho
      hnd (some i, false) (some i, true) hne hmA hmB
      (joint_not_share _ _ _ (Sum.inl_injective.ne hne))
      (fun p => |(overlap X.D.N p.1 p.2 - expectedSelfOverlap X.D (X.past s x i)) / X.widths s i| ^ a)
    rw [joint_cut_share _ hnd i] at key
    have hbound := geo.localMoment (SKSharp.Low.depth s) hdep (X.offsets s i) (X.widths s i)
      (hstage.1 i) x hx a ha2
    exact key.le.trans hbound

end SKSharp.Lower.Proofs
