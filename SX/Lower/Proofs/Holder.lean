module
public import SX.Lower.Statements.Start
public import SX.Lower.Statements.Growth
public import UShortProductMoments
public import HeatPairTrialMarginal
public import PlacementComb

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

private theorem momentBound_of_finite {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω)
    (f : Ω → ℝ) {p : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∫ σ, |f σ| ^ p ∂μ ≤ B ^ p) :
    SKSharp.MomentBound μ p f B := by
  have := Fintype.ofFinite Ω
  refine ⟨?_, hB, h⟩
  refine memLp_top_of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ σ, |f σ|) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

private theorem abs_prod_integral_le {Ω I : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset I) (Y : I → Ω → ℝ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ S, ∫ σ, |Y i σ| ^ (2 * S.card) ∂μ ≤ B ^ (2 * S.card)) :
    ∫ σ, |∏ i ∈ S, Y i σ| ∂μ ≤ B ^ S.card := by
  have hM : ∀ i ∈ S, SKSharp.MomentBound μ (2 * S.card) (Y i) B :=
    fun i hi => momentBound_of_finite μ (Y i) hB.le (h i hi)
  have hsq := SKSharp.UpperFlank.product_moment_bound μ (s := S) (X := Y) 2 hM
  have hl2 : B ^ (2 * S.card) = (B ^ S.card) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hl2] at hsq
  set l : ℝ := B ^ S.card with hl
  have hlpos : 0 < l := pow_pos hB _
  have hpt : ∀ σ, |∏ i ∈ S, Y i σ| ≤ (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l) := by
    intro σ
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|∏ i ∈ S, Y i σ| - l)]
  have := Fintype.ofFinite Ω
  have hint : Integrable (fun σ => (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l)) μ :=
    Integrable.of_finite
  have hi1 : Integrable (fun σ => |∏ i ∈ S, Y i σ| ^ 2) μ := Integrable.of_finite
  calc ∫ σ, |∏ i ∈ S, Y i σ| ∂μ
      ≤ ∫ σ, (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l) ∂μ :=
        integral_mono Integrable.of_finite hint (fun σ => hpt σ)
    _ = (∫ σ, |∏ i ∈ S, Y i σ| ^ 2 ∂μ + l ^ 2) / (2 * l) := by
        rw [integral_div, integral_add hi1 (integrable_const _), integral_const]
        simp
    _ ≤ (l ^ 2 + l ^ 2) / (2 * l) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ = l := by field_simp; ring

private theorem int_sub_const {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ) (c : ℝ) : ∫ σ, (F σ - c) ∂μ = (∫ σ, F σ ∂μ) - c := by
  have h1 : Integrable F μ := Integrable.of_finite
  rw [integral_sub h1 (integrable_const c), integral_const]
  simp

private theorem abs_sum_integral_le {Ω I : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Finset I) (c : I → ℝ) (Q : I → Ω → ℝ) (B : I → ℝ)
    (hB : ∀ a ∈ A, ∫ σ, |Q a σ| ∂μ ≤ B a) :
    |∫ σ, ∑ a ∈ A, c a * Q a σ ∂μ| ≤ ∑ a ∈ A, |c a| * B a := by
  have := Fintype.ofFinite Ω
  calc |∫ σ, ∑ a ∈ A, c a * Q a σ ∂μ|
      ≤ ∫ σ, |∑ a ∈ A, c a * Q a σ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ σ, ∑ a ∈ A, |c a| * |Q a σ| ∂μ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro σ
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ = ∑ a ∈ A, |c a| * ∫ σ, |Q a σ| ∂μ := by
        rw [integral_finsetSum A (fun a _ => Integrable.of_finite)]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a ∈ A, |c a| * B a :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hB a ha) (abs_nonneg _)

private theorem jointExpect_repr (D : SKUpper.Trial) (ht : 0 < D.ρ) {O : Type}
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (O → Configuration D.N)),
      ∀ G : (O → Configuration D.N) → ℝ, SKSharp.jointExpect D ht T G = ∫ σ, G (Φ σ) ∂μ :=
  ⟨SKSharp.Heat.CompactShape.Outcome (Configuration D.N) (SKSharp.Heat.CompactShape.shapeOf T).1,
    inferInstance, inferInstance,
    SKSharp.Heat.CompactShape.outcomeSingleton (S := Configuration D.N)
      (SKSharp.Heat.CompactShape.shapeOf T).1,
    SKSharp.Heat.CompactShape.spinLaw (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s
      (SKSharp.Heat.CompactShape.shapeOf T).1 (SKSharp.Heat.CompactShape.shapeOf T).2,
    SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _,
    fun σ => SKSharp.Heat.Sites.old
      (SKSharp.Heat.CompactShape.readName (SKSharp.Heat.CompactShape.shapeOf T).1 σ),
    fun _ => rfl⟩

private theorem jointExpect_sub_const {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (G : (O → Configuration D.N) → ℝ) (c : ℝ) :
    SKSharp.jointExpect D ht T (fun z => G z - c) = SKSharp.jointExpect D ht T G - c := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr, hr]
  exact int_sub_const μ (fun σ => G (Φ σ)) c

private theorem jointExpect_abs_sum_le {O I : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (A : Finset I) (c : I → ℝ) (Q : I → (O → Configuration D.N) → ℝ) (B : I → ℝ)
    (hB : ∀ a ∈ A, SKSharp.jointExpect D ht T (fun z => |Q a z|) ≤ B a) :
    |SKSharp.jointExpect D ht T (fun z => ∑ a ∈ A, c a * Q a z)| ≤ ∑ a ∈ A, |c a| * B a := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr]
  refine abs_sum_integral_le μ A c (fun a σ => Q a (Φ σ)) B fun a ha => ?_
  have := hB a ha
  rw [hr] at this
  exact this

private theorem jointExpect_abs_prod_le {O I : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (S : Finset I) (Y : I → (O → Configuration D.N) → ℝ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ S, SKSharp.jointExpect D ht T (fun z => |Y i z| ^ (2 * S.card)) ≤
      B ^ (2 * S.card)) :
    SKSharp.jointExpect D ht T (fun z => |∏ i ∈ S, Y i z|) ≤ B ^ S.card := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr]
  simp only [hr] at h
  exact abs_prod_integral_le μ S (fun i σ => Y i (Φ σ)) hB h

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

private theorem nodup_head (x y : X) (q : SKSharp.Heat.ClockLevel) (c d : X)
    (b : List (SKSharp.Heat.ClockLevel × X × X))
    (h : (names x y ((q, c, d) :: b)).Nodup) :
    c ≠ d ∧ c ∉ names x y b ∧ d ∉ names x y b ∧ (names x y b).Nodup := by
  rw [names_cons] at h
  obtain ⟨hcd, h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd, h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self), fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem mem_labels (x y : X) (p : SKSharp.Heat.ClockLevel)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) (z : X) :
    z ∈ (SKSharp.Heat.Placement.combTree x y p b).labels ↔ z ∈ names x y b := by
  rw [labels_eq, Multiset.mem_coe]

private theorem mem_names_of_mem (x y : X) (q : SKSharp.Heat.ClockLevel) (c d : X)
    (b : List (SKSharp.Heat.ClockLevel × X × X)) (h : (q, c, d) ∈ b) :
    c ∈ names x y b ∧ d ∈ names x y b := by
  have hc : c ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  have hd : d ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  exact ⟨List.mem_append_left _ hc, List.mem_append_left _ hd⟩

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

private theorem joint_not_share {j : ℕ} (x : SKSharp.JointTimes j)
    (a c : SKSharp.JointName j ⊕ (ℕ × Bool))
    (hac : a ≠ c) : ¬ (SKSharp.jointTree x).shareLeaf a c :=
  not_shareLeaf_comb _ _ _ _ _ _ hac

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
  have hp := trialNamedEndpoint_pair D hn hN ht hc hν T ho hd (Sum.inl_injective.ne hab)
    ha hb hs F
  dsimp only at hp
  refine Eq.trans ?_ hp
  exact namedEval_bridge D ht.1 T ho _ (by simp) (by simp) F

end Pair

section Charge

open SKSharp.Low SKSharp.Heat SKSharp.Heat.MarkedNames

private theorem charge_moment {P : Parameters} (X : Sample P) (g : ℕ) (geo : X.Geo g)
    (charts : X.Charts) (shared : Shared) (s : History.Word) (hdep : depth s ≤ X.d)
    (e : Bool) (x : ℝ) (hx : x ∈ X.region) (i : Fin s.length) (a : ℕ) (ha2 : 2 ≤ a) :
    SKSharp.jointExpect X.D X.ht.1 (SKSharp.jointTree (X.times s e x))
      (fun z => |X.growthFactor X.D.N s i x z| ^ a) ≤ ((2:ℝ)^g * (a:ℝ)^7)^a := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
  have hν := (shared.norm.1 X.D _ hn hN X.ht X.hc X.mass).2.2.1
  have hS := shared.expand.2.2.2.1 X.D (X.n - 1) hn hN X.ht X.hc X.mass s.length 3
    (Finset.range 4) (le_refl 3) (by simp) (X.times s e x) (charts.strict s hdep e x hx)
    (fun _ => 0) (X.atSize (X.n - 1 + 1) s x) (X.test s x) (charts.cast s x).1
    (charts.cast s x).2 (charts.ignore s x)
  have ho := hS.1
  have hlab := hS.2.2.1
  have hnd : (SKSharp.jointTree (X.times s e x)).labels.Nodup := by
    rw [hlab]; exact (Heat.Sites.emptyNames _).nodup
  have hmA : (Sum.inl (some i, false) : Name (SKSharp.JointName s.length)) ∈
      (SKSharp.jointTree (X.times s e x)).labels := by
    rw [hlab]; exact SKSharp.Heat.MarkedNames.active_original ∅ _
  have hmB : (Sum.inl (some i, true) : Name (SKSharp.JointName s.length)) ∈
      (SKSharp.jointTree (X.times s e x)).labels := by
    rw [hlab]; exact SKSharp.Heat.MarkedNames.active_original ∅ _
  have hne : ((some i, false) : SKSharp.JointName s.length) ≠ (some i, true) := by simp
  have key := jointExpect_pair X.D hn hN X.ht X.hc hν (SKSharp.jointTree (X.times s e x)) ho
    hnd (some i, false) (some i, true) hne hmA hmB
    (joint_not_share _ _ _ (Sum.inl_injective.ne hne))
    (fun p => |(overlap X.D.N p.1 p.2 - expectedSelfOverlap X.D (X.past s x i)) /
      X.widths s i| ^ a)
  rw [joint_cut_share _ hnd i] at key
  have hbound := geo.localMoment (depth s) hdep (X.offsets s i) (X.widths s i)
    ((charts.stages s hdep).1 i) x hx a ha2
  exact key.le.trans hbound

end Charge

private theorem card_suffix (m : ℕ) (a : Fin m) :
    (Finset.univ.filter fun i : Fin m => a.val ≤ i.val).card = m - a.val := by
  have h : (Finset.univ.filter fun i : Fin m => a.val ≤ i.val) = Finset.Ici a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact Fin.le_def.symm
  rw [h, Fin.card_Ici]

private theorem prod_step {m : ℕ} (G : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    ∏ i : Fin (m + 1), (if a.val ≤ i.val then G i else 1) =
      (∏ i : Fin m, if a.val ≤ i.val then G (Fin.castSucc i) else 1) * G (Fin.last m) := by
  have ha : a.val ≤ m := Nat.lt_succ_iff.mp a.isLt
  rw [Fin.prod_univ_castSucc]
  simp [ha]

private theorem prod_last_eq_one {m : ℕ} (G : Fin m → ℝ) :
    ∏ i : Fin m, (if m ≤ i.val then G i else 1) = 1 :=
  Finset.prod_eq_one fun i _ => by
    have h : ¬ (m ≤ i.val) := not_le.mpr i.isLt
    simp [h]

private noncomputable def mB (g k : ℕ) : ℝ := (2:ℝ) ^ g * ((2 * k : ℕ) : ℝ) ^ 7

private theorem mB_pos (g k : ℕ) (hk : 1 ≤ k) : 0 < mB g k := by
  unfold mB
  have : (0:ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  positivity

private theorem one_le_mB (g n : ℕ) (hn : 1 ≤ n) : 1 ≤ mB g n := by
  unfold mB
  have h2 : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have h3 : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 7 := one_le_pow₀ h2
  have h4 : (1:ℝ) ≤ (2:ℝ) ^ g := one_le_pow₀ (by norm_num)
  nlinarith

section Algebra

open SKSharp.Low

variable {P : Parameters} (X : Sample P)

private theorem growthFactor_prev (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (i : Fin u.length) (z : SKSharp.JointName (e :: u).length → Configuration N) :
    X.growthFactor N u i x (Sample.prev z) =
      X.growthFactor N (e :: u) (Fin.castSucc i) x z := by
  simp only [Sample.growthFactor, Sample.prev, Sample.widths, Sample.past, Sample.offsets,
    Fin.snoc_castSucc]
  rfl

private theorem growthFactor_last (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (z : SKSharp.JointName (e :: u).length → Configuration N) :
    X.growthFactor N (e :: u) (Fin.last u.length) x z =
      (overlap N (z (some (Fin.last u.length), false)) (z (some (Fin.last u.length), true)) -
        SKUpper.expectedSelfOverlap X.D (X.mark u e x)) / X.width u := by
  simp only [Sample.growthFactor, Sample.past, Sample.widths, Sample.offsets, Sample.mark,
    Fin.snoc_last]

private theorem atSize_cons (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (z : SKSharp.JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z = X.atSize N u x (Sample.prev z) *
        X.growthFactor N (e :: u) (Fin.last u.length) x z -
      X.average u e x (X.extend u e x (X.test u x)) := by
  rw [growthFactor_last]
  rfl

private theorem extend_rep (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (c : Fin (u.length + 1) → ℝ)
    (hu : ∀ z : SKSharp.JointName u.length → Configuration N, X.atSize N u x z =
      ∑ a, c a * ∏ i : Fin u.length, if a.val ≤ i.val then X.growthFactor N u i x z else 1)
    (z : SKSharp.JointName (e :: u).length → Configuration N) :
    X.atSize N u x (Sample.prev z) * X.growthFactor N (e :: u) (Fin.last u.length) x z =
      ∑ a : Fin (u.length + 1), c a * ∏ i : Fin (u.length + 1),
        if a.val ≤ i.val then X.growthFactor N (e :: u) i x z else 1 := by
  rw [hu (Sample.prev z), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [growthFactor_prev]
  rw [prod_step (fun i => X.growthFactor N (e :: u) i x z) a]
  ring

private theorem rep_cons (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (c : Fin (u.length + 1) → ℝ) (avg : ℝ)
    (hu : ∀ z : SKSharp.JointName u.length → Configuration N, X.atSize N u x z =
      ∑ a, c a * ∏ i : Fin u.length, if a.val ≤ i.val then X.growthFactor N u i x z else 1)
    (havg : X.average u e x (X.extend u e x (X.test u x)) = avg)
    (z : SKSharp.JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z = ∑ a : Fin (u.length + 1 + 1),
      (Fin.snoc (α := fun _ => ℝ) c (-avg) a) * ∏ i : Fin (u.length + 1),
        if a.val ≤ i.val then X.growthFactor N (e :: u) i x z else 1 := by
  rw [atSize_cons, ← havg, Fin.sum_univ_castSucc]
  have hlast : ∏ i : Fin (u.length + 1),
      (if (Fin.last (u.length + 1)).val ≤ i.val then X.growthFactor N (e :: u) i x z
        else 1) = 1 := by
    rw [Fin.val_last]
    exact prod_last_eq_one (fun i : Fin (u.length + 1) => X.growthFactor N (e :: u) i x z)
  rw [hlast, extend_rep X N e u x c hu z]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
  ring

end Algebra

private theorem mB_mono_card (g k c : ℕ) (hc : c ≤ k) :
    (2:ℝ) ^ g * ((2 * c : ℕ) : ℝ) ^ 7 ≤ mB g k := by
  unfold mB
  have h : ((2 * c : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * c ≤ 2 * k)
  have h0 : (0:ℝ) ≤ ((2 * c : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 7) (by positivity)

private theorem two_mB_le (g n : ℕ) (hn : 1 ≤ n) : 2 * mB g n ≤ (2:ℝ) ^ ((g + 15) * n) := by
  unfold mB
  have hn2 : (n:ℝ) ≤ (2:ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h1 : ((2 * n : ℕ) : ℝ) ≤ (2:ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    linarith
  have h2 : ((2 * n : ℕ) : ℝ) ^ 7 ≤ ((2:ℝ) ^ (n + 1)) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 7
  have hexp : g + 8 + 7 * n ≤ (g + 15) * n := by nlinarith
  calc 2 * ((2:ℝ) ^ g * ((2 * n : ℕ) : ℝ) ^ 7)
      = (2:ℝ) ^ (g + 1) * ((2 * n : ℕ) : ℝ) ^ 7 := by ring
    _ ≤ (2:ℝ) ^ (g + 1) * ((2:ℝ) ^ (n + 1)) ^ 7 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2:ℝ) ^ (g + 8 + 7 * n) := by
        rw [← pow_mul, ← pow_add]
        ring_nf
    _ ≤ (2:ℝ) ^ ((g + 15) * n) := pow_le_pow_right₀ (by norm_num) hexp

section Induction

open SKSharp.Low

variable {P : Parameters}

private def ChargeMoments (X : Sample P) (g : ℕ) : Prop :=
  ∀ s : History.Word, depth s ≤ X.d → ∀ e : Bool, ∀ x ∈ X.region, ∀ i : Fin s.length,
    ∀ a : ℕ, 2 ≤ a →
      SKSharp.jointExpect X.D X.ht.1 (SKSharp.jointTree (X.times s e x))
        (fun z => |X.growthFactor X.D.N s i x z| ^ a) ≤ ((2:ℝ)^g * (a:ℝ)^7)^a

private theorem rep_induction (X : Sample P) (g : ℕ) (hC : X.Charts) (hF : ChargeMoments X g)
    (k : ℕ) (hk : k ≤ X.d + 1) (x : ℝ) (hx : x ∈ X.region) (u : History.Word)
    (hu : u.length ≤ k) :
    X.atSize X.D.N u x = X.test u x ∧
      ∃ c : Fin (u.length + 1) → ℝ,
        (∀ N z, X.atSize N u x z = ∑ a, c a * ∏ i : Fin u.length,
          if a.val ≤ i.val then X.growthFactor N u i x z else 1) ∧
        ∑ a, |c a| * mB g k ^ (u.length - a.val) ≤ (2 * mB g k) ^ u.length := by
  induction u with
  | nil =>
    refine ⟨rfl, fun _ => 1, fun N z => ?_, ?_⟩
    · simp [Sample.atSize]
    · simp
  | cons e u ih =>
    have hk1 : u.length + 1 ≤ k := by simpa using hu
    have hdepth : depth (e :: u) ≤ X.d := by
      unfold depth
      simp only [List.length_cons]
      omega
    obtain ⟨ih1, c, ih2, ih3⟩ := ih (by omega)
    have hY : X.Y (e :: u) false x = 0 := by
      rw [Sample.Charts.constant hC (e :: u) hdepth false x hx]
      simp
    have havg : X.average u e x (X.extend u e x (X.test u x)) =
        SKSharp.jointExpect X.D X.ht.1 (SKSharp.jointTree (X.times (e :: u) false x))
          (X.extend u e x (X.test u x)) := by
      have h := hY
      simp only [Sample.Y] at h
      have htest : X.test (e :: u) x = fun w =>
          X.extend u e x (X.test u x) w - X.average u e x (X.extend u e x (X.test u x)) := rfl
      rw [htest, jointExpect_sub_const] at h
      linarith
    have hext : ∀ z, X.extend u e x (X.test u x) z =
        X.atSize X.D.N u x (Sample.prev z) *
          X.growthFactor X.D.N (e :: u) (Fin.last u.length) x z := by
      intro z
      rw [growthFactor_last, ih1]
      rfl
    have hF_eq : X.extend u e x (X.test u x) = fun z =>
        ∑ a : Fin (u.length + 1), c a * ∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1 := by
      funext z
      rw [hext z]
      exact extend_rep X X.D.N e u x c (ih2 X.D.N) z
    have hbound_avg : |X.average u e x (X.extend u e x (X.test u x))| ≤
        ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) := by
      rw [havg, hF_eq]
      refine jointExpect_abs_sum_le X.D X.ht.1 _ Finset.univ c
        (fun a z => ∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1)
        (fun a => mB g k ^ (u.length + 1 - a.val)) ?_
      intro a _
      have hQ : (fun z => |∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1|) =
          fun z => |∏ i ∈ Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val),
            X.growthFactor X.D.N (e :: u) i x z| := by
        funext z
        rw [Finset.prod_filter]
      rw [hQ]
      have key := jointExpect_abs_prod_le X.D X.ht.1
        (SKSharp.jointTree (X.times (e :: u) false x))
        (Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val))
        (fun i z => X.growthFactor X.D.N (e :: u) i x z) (mB_pos g k (by omega)) ?_
      · rw [card_suffix] at key
        exact key
      · intro i hi
        have hcard : (Finset.univ.filter
            (fun i : Fin (u.length + 1) => a.val ≤ i.val)).card ≤ k :=
          (Finset.card_filter_le _ _).trans (by simp; omega)
        have h := hF (e :: u) hdepth false x hx i
          (2 * (Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val)).card)
          (by have := Finset.card_pos.mpr ⟨i, hi⟩; omega)
        refine h.trans ?_
        have hc := mB_mono_card g k _ hcard
        push_cast at hc ⊢
        exact pow_le_pow_left₀ (by positivity) hc _
    refine ⟨?_, Fin.snoc (α := fun _ => ℝ) c
      (-(X.average u e x (X.extend u e x (X.test u x)))), ?_, ?_⟩
    · funext w
      rw [atSize_cons, ih1, growthFactor_last]
      rfl
    · intro N z
      exact rep_cons X N e u x c _ (ih2 N) rfl z
    · show ∑ a : Fin (u.length + 1 + 1),
          |Fin.snoc (α := fun _ => ℝ) c
            (-(X.average u e x (X.extend u e x (X.test u x)))) a| *
              mB g k ^ (u.length + 1 - a.val)
          ≤ (2 * mB g k) ^ (u.length + 1)
      have hsnoc : ∑ a : Fin (u.length + 1 + 1),
          |Fin.snoc (α := fun _ => ℝ) c
            (-(X.average u e x (X.extend u e x (X.test u x)))) a| *
              mB g k ^ (u.length + 1 - a.val) =
          ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) +
            |X.average u e x (X.extend u e x (X.test u x))| := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
      have hS : ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) =
          mB g k * ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length - a.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hexp : u.length + 1 - a.val = (u.length - a.val) + 1 := by
          have := a.isLt
          omega
        rw [hexp, pow_succ]
        ring
      rw [hsnoc, hS]
      have hpos : 0 ≤ mB g k := (mB_pos g k (by omega)).le
      have hmul := mul_le_mul_of_nonneg_left ih3 hpos
      have havg_le : |X.average u e x (X.extend u e x (X.test u x))| ≤
          mB g k * ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length - a.val) :=
        hS ▸ hbound_avg
      have e2 : (2 * mB g k) ^ (u.length + 1) =
          2 * (mB g k * (2 * mB g k) ^ u.length) := by ring
      rw [e2]
      linarith

private theorem polynomial (X : Sample P) (g : ℕ) (hC : X.Charts) (hF : ChargeMoments X g)
    (s : History.Word) (hs : depth s ≤ X.d) (x : ℝ) (hx : x ∈ X.region) :
    X.atSize X.D.N s x = X.test s x ∧
    ∃ c : Fin (s.length+1) → ℝ, (∑ a, |c a|) ≤ Sides.price (depth s) (g + 15) ∧
      ∀ N z, X.atSize N s x z = ∑ a, c a * ∏ i : Fin s.length,
        if a.val ≤ i.val then X.growthFactor N s i x z else 1 := by
  have hs' : s.length ≤ X.d + 1 := by unfold depth at hs; omega
  obtain ⟨hat, c, hrep, hW⟩ := rep_induction X g hC hF s.length hs' x hx s le_rfl
  refine ⟨hat, c, ?_, fun N z => hrep N z⟩
  have hsum : ∑ a, |c a| ≤ ∑ a, |c a| * mB g s.length ^ (s.length - a.val) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : 1 ≤ mB g s.length ^ (s.length - a.val) := by
      rcases Nat.eq_zero_or_pos s.length with h0 | hpos
      · have : s.length - a.val = 0 := by
          have := a.isLt
          omega
        rw [this, pow_zero]
      · exact one_le_pow₀ (one_le_mB g s.length hpos)
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  show ∑ a, |c a| ≤ (2:ℝ) ^ ((g + 15) * (depth s + 1) ^ 2)
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · have hW0 : (2 * mB g s.length) ^ s.length ≤ 1 := by
      simp [h0]
    have hp1 : (1:ℝ) ≤ (2:ℝ) ^ ((g + 15) * (depth s + 1) ^ 2) :=
      one_le_pow₀ (by norm_num)
    exact hsum.trans (hW.trans (hW0.trans hp1))
  · have hdep : depth s + 1 = s.length := by
      unfold depth
      omega
    rw [hdep]
    have h2 := two_mB_le g s.length hpos
    have hmB := mB_pos g s.length hpos
    calc ∑ a, |c a| ≤ ∑ a, |c a| * mB g s.length ^ (s.length - a.val) := hsum
      _ ≤ (2 * mB g s.length) ^ s.length := hW
      _ ≤ ((2:ℝ) ^ ((g + 15) * s.length)) ^ s.length :=
          pow_le_pow_left₀ (by linarith) h2 _
      _ = (2:ℝ) ^ ((g + 15) * s.length ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring

end Induction

private theorem momentBound_sum {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (S : Finset I) (c : I → ℝ)
    (F : I → Ω → ℝ) (B : I → ℝ)
    (h : ∀ i ∈ S, SKSharp.MomentBound μ k (F i) (B i)) :
    SKSharp.MomentBound μ k (fun z => ∑ i ∈ S, c i * F i z)
      (∑ i ∈ S, |c i| * B i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨memLp_const (μ := μ) (p := ⊤) (0:ℝ) |>.ae_eq ?_, le_refl _, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => by simp
    · simp [hk.ne']
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, SKSharp.MomentBound μ k (F j) (B j) :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hsum := (h i (Finset.mem_insert_self i S)).scale (c i)
    have hadd := hsum.add (ih hS) hk
    have hfun : (fun z => ∑ j ∈ insert i S, c j * F j z) =
        (fun z => c i * F i z) + (fun z => ∑ j ∈ S, c j * F j z) := by
      funext z
      simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    exact hadd

section Final

open SKSharp.Low

variable {P : Parameters}

private theorem holder_bound (X : Sample P) (g : ℕ) (geo : X.Geo g) (charts : X.Charts)
    (shared : Shared) (s : History.Word) (hs : depth s ≤ X.d)
    (e : Bool) (x : ℝ) (hx : x ∈ X.region) (k : ℕ) (hk : 1 ≤ k) (hk64 : k ≤ 64) :
    SKSharp.jointExpect X.D X.ht.1 (SKSharp.jointTree (X.times s e x))
      (fun z => |X.test s x z|^k) ≤
        (Sides.price (depth s) (g + 15) *
          ((2:ℝ)^g * ((128 * (s.length+1) : ℕ):ℝ)^7) ^ s.length) ^ k := by
  classical
  have hF : ChargeMoments X g := fun s hs e x hx i a ha =>
    charge_moment X g geo charts shared s hs e x hx i a ha
  let T := SKSharp.jointTree (X.times s e x)
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr X.D X.ht.1 T
  obtain ⟨hat, c, hc, hrep⟩ := polynomial X g charts hF s hs x hx
  let suffix (a : Fin (s.length + 1)) :=
    Finset.univ.filter fun i : Fin s.length => a.val ≤ i.val
  let mono (a : Fin (s.length + 1)) (z : SKSharp.JointName s.length → Configuration X.D.N) :=
    ∏ i ∈ suffix a, X.growthFactor X.D.N s i x z
  have hpoint : ∀ z, X.test s x z = ∑ a : Fin (s.length + 1), c a * mono a z := by
    intro z
    rw [← hat, hrep X.D.N z]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mono, suffix, Finset.prod_filter]
  let Q : ℕ := 128 * (s.length + 1)
  let H : ℝ := (2:ℝ)^g * ((Q : ℕ):ℝ)^7
  have hH : 1 ≤ H := by
    have hm1 : (1:ℝ) ≤ ((Q:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hpow : (1:ℝ) ≤ ((Q:ℕ):ℝ)^7 := one_le_pow₀ hm1
    have htwo : (1:ℝ) ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num)
    nlinarith
  have hmono : ∀ a : Fin (s.length+1),
      SKSharp.MomentBound μ k (fun z => mono a (Φ z)) (H ^ (suffix a).card) := by
    intro a
    let S := suffix a
    have hB : 0 < H ^ k := by positivity
    have hprod := jointExpect_abs_prod_le X.D X.ht.1 T S
      (fun i z => (X.growthFactor X.D.N s i x z)^k) hB ?_
    · have hmoment : ∫ z, |mono a (Φ z)|^k ∂μ ≤ (H ^ S.card)^k := by
        have heq : (fun z => |mono a (Φ z)|^k) =
            fun z => |∏ i ∈ S, (X.growthFactor X.D.N s i x (Φ z))^k| := by
          funext z
          simp only [mono, S, Finset.prod_pow, abs_pow]
        rw [heq, ← pow_mul, mul_comm, pow_mul]
        rw [hr] at hprod
        exact hprod
      exact momentBound_of_finite μ (fun z => mono a (Φ z)) (by positivity) hmoment
    · intro i hi
      have hcard : S.card ≤ s.length := (Finset.card_filter_le _ _).trans (by simp)
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hq : 2 ≤ 2 * S.card * k := by nlinarith
      have hqmax : 2 * S.card * k ≤ Q := by
        have : S.card * k ≤ s.length * 64 := Nat.mul_le_mul hcard hk64
        have h2 : 2 * S.card * k = 2 * (S.card * k) := by ring
        dsimp [Q]; omega
      have hmarg := hF s hs e x hx i (2 * S.card * k) hq
      have hrew : (fun z => |(X.growthFactor X.D.N s i x z)^k|^(2*S.card)) =
          fun z => |X.growthFactor X.D.N s i x z|^(2*S.card*k) := by
        funext z
        rw [abs_pow, ← pow_mul]
        congr 1
        ring
      rw [hrew]
      have hQ' : ((2:ℝ)^g * ((2*S.card*k:ℕ):ℝ)^7) ≤ H := by
        have hcast : ((2*S.card*k:ℕ):ℝ) ≤ ((Q:ℕ):ℝ) := by exact_mod_cast hqmax
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcast 7)
          (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity) hQ' (2*S.card*k)
      have hBpow : H^(2*S.card*k) = (H^k)^(2*S.card) := by
        rw [← pow_mul]
        congr 1
        ring
      exact hmarg.trans (hpow.trans_eq hBpow)
  have hsum := momentBound_sum μ (by omega : 0 < k) Finset.univ c
    (fun a z => mono a (Φ z)) (fun a => H^(suffix a).card) (fun a _ => hmono a)
  have hsumBound : (∑ a : Fin (s.length+1), |c a| * H^(suffix a).card) ≤
      Sides.price (depth s) (g + 15) * H^s.length := by
    calc ∑ a : Fin (s.length+1), |c a| * H^(suffix a).card
        ≤ ∑ a : Fin (s.length+1), |c a| * H^s.length := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hH ((Finset.card_filter_le _ _).trans (by simp)))
            (abs_nonneg _)
      _ = (∑ a : Fin (s.length+1), |c a|) * H^s.length := by rw [Finset.sum_mul]
      _ ≤ Sides.price (depth s) (g + 15) * H^s.length :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
  have hpoint' : (fun z => |X.test s x (Φ z)|^k) =
      fun z => |∑ a : Fin (s.length+1), c a * mono a (Φ z)|^k := by
    funext z
    rw [hpoint]
  rw [hr, hpoint']
  exact hsum.bound.trans (pow_le_pow_left₀ (by positivity) hsumBound k)

private theorem price_arith (g p K : ℕ) (L m : ℕ) (hm : m ≤ L) (hL : 1 ≤ L)
    (k : ℕ) (hk64 : k ≤ 64) (hK : 64 * (p + g + 63) ≤ K) :
    ((2:ℝ)^(p * L^2) * ((2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7) ^ m) ^ k ≤
      (2:ℝ)^(K * L^2) := by
  have hLpow : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hQ : ((128 * (m+1) : ℕ):ℝ) ≤ (2:ℝ)^(9*L) := by
    have hsmall : ((128 * (m+1) : ℕ):ℝ) ≤ 256 * (L:ℝ) := by
      have : 128 * (m+1) ≤ 256 * L := by omega
      exact_mod_cast this
    have h256 : (256:ℝ) * L ≤ (2:ℝ)^(8+L) := by
      calc (256:ℝ) * L = (2:ℝ)^8 * L := by norm_num
        _ ≤ (2:ℝ)^8 * (2:ℝ)^L := mul_le_mul_of_nonneg_left hLpow (by positivity)
        _ = (2:ℝ)^(8+L) := by rw [← pow_add]
    exact hsmall.trans (h256.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hbase : (2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7 ≤ (2:ℝ)^((g+63)*L) := by
    calc _ ≤ (2:ℝ)^g * ((2:ℝ)^(9*L))^7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ 7) (by positivity)
      _ = (2:ℝ)^(g+63*L) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2:ℝ)^((g+63)*L) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hHpow : ((2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7)^m ≤ (2:ℝ)^((g+63)*L^2) := by
    calc _ ≤ ((2:ℝ)^((g+63)*L))^m := pow_le_pow_left₀ (by positivity) hbase _
      _ = (2:ℝ)^((g+63)*L*m) := by rw [← pow_mul]
      _ ≤ (2:ℝ)^((g+63)*L^2) := by
          apply pow_le_pow_right₀ (by norm_num)
          have : (g+63)*L*m ≤ (g+63)*L*L := Nat.mul_le_mul_left _ (by omega)
          nlinarith
  have hb : (2:ℝ)^(p * L^2) * ((2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7) ^ m ≤
      (2:ℝ)^((p+g+63)*L^2) := by
    calc _ ≤ (2:ℝ)^(p*L^2) * (2:ℝ)^((g+63)*L^2) :=
          mul_le_mul_of_nonneg_left hHpow (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h1 : 1 ≤ (2:ℝ)^(p * L^2) * ((2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7) ^ m := by
    have hp1 : (1:ℝ) ≤ (2:ℝ)^(p * L^2) := one_le_pow₀ (by norm_num)
    have h1' : (1:ℝ) ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num)
    have h2' : (1:ℝ) ≤ ((128 * (m+1) : ℕ):ℝ)^7 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 128 * (m+1)))
    exact one_le_mul_of_one_le_of_one_le hp1
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1' h2'))
  calc _ ≤ ((2:ℝ)^(p * L^2) * ((2:ℝ)^g * ((128 * (m+1) : ℕ):ℝ)^7) ^ m)^64 :=
        pow_le_pow_right₀ h1 hk64
    _ ≤ ((2:ℝ)^((p+g+63)*L^2))^64 := pow_le_pow_left₀ (by positivity) hb 64
    _ = (2:ℝ)^(64*(p+g+63)*L^2) := by rw [← pow_mul]; congr 1; ring
    _ ≤ (2:ℝ)^(K * L^2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hK)

end Final

public theorem Holder : SKSharp.Low.HolderStatement := by
  intro shared geometry charts _restrict P
  obtain ⟨g, hAlong⟩ := geometry P
  refine ⟨64 * ((g + 15) + g + 63), ?_⟩
  intro K hK
  filter_upwards [hAlong, charts P] with b hb hc
  filter_upwards [hb, hc] with n hn hnC
  intro X hXb hXn
  have hgeo := hn X hXb hXn
  have hchart := hnC X hXb hXn
  intro s hs e x hx k hk hk64
  have hholder := holder_bound X g hgeo hchart shared s hs e x hx k hk hk64
  refine hholder.trans ?_
  have hm : s.length + 1 ≤ SKSharp.Low.depth s + 1 + 1 := by
    unfold SKSharp.Low.depth; omega
  have hm' : s.length ≤ SKSharp.Low.depth s + 1 := by omega
  show ((2:ℝ)^((g+15) * (SKSharp.Low.depth s + 1)^2) * _) ^ k ≤
    (2:ℝ)^(K * (SKSharp.Low.depth s + 1)^2)
  exact price_arith g (g + 15) K (SKSharp.Low.depth s + 1) s.length (by omega) (by omega)
    k hk64 hK

end SKSharp.Lower.Proofs
