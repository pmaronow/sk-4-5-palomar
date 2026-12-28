module
public import SX.Lower.Statements.Cubic
import SitesOriginal
import SitesMarginal
import SitesNative
import SitesRun
import SitesLinear
import SitesScalar
import HeatPairTrialMarginal
import HeatCubicTrialFamily
import HeatCubicSitePayoff
import HeatGridSupported
import PlacementComb
import SidesGrowth

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactShape Heat.CompactRow Heat.Placement
open Heat.Spine Thermal
open SKSharp.Low

set_option maxHeartbeats 1000000

private noncomputable instance instDecNameClip {O : Type} : DecidableEq (Name O) :=
  Classical.decEq _

private theorem clip_err {U x : ℝ} (hU : 0 < U) :
    |x - SKUpper.clip U x| ≤ 2 * ((U ^ 20)⁻¹ * |x| ^ 21) := by
  have hclip : |SKUpper.clip U x| ≤ |x| := clip_abs_le_input hU.le
  have htri : |x - SKUpper.clip U x| ≤ 2 * |x| := by
    calc |x - SKUpper.clip U x| ≤ |x| + |SKUpper.clip U x| := abs_sub _ _
      _ ≤ |x| + |x| := add_le_add le_rfl hclip
      _ = 2 * |x| := by ring
  by_cases hx : |x| ≤ U
  · rw [clip_eq_input hx]
    simp only [sub_self, abs_zero]
    positivity
  · have hxU : U < |x| := lt_of_not_ge hx
    have hratio : 1 ≤ |x| / U := (le_div_iff₀ hU).2 (by linarith)
    have hpow : 1 ≤ (|x| / U) ^ 20 := one_le_pow₀ hratio
    have hmul : |x| ≤ (U ^ 20)⁻¹ * |x| ^ 21 := by
      calc |x| = |x| * 1 := by ring
        _ ≤ |x| * (|x| / U) ^ 20 := mul_le_mul_of_nonneg_left hpow (abs_nonneg x)
        _ = (U ^ 20)⁻¹ * |x| ^ 21 := by field_simp
    exact htri.trans (mul_le_mul_of_nonneg_left hmul (by norm_num))

private theorem cap_inv_pow {r : ℝ} (hr : 0 < r) :
    (((Real.sqrt r)⁻¹) ^ 20)⁻¹ = r ^ 10 := by
  rw [inv_pow, inv_inv]
  calc Real.sqrt r ^ 20 = (Real.sqrt r ^ 2) ^ 10 := by ring
    _ = r ^ 10 := by rw [Real.sq_sqrt hr.le]

private theorem cap_err {r x : ℝ} (hr : 0 < r) :
    |x - SKUpper.clip (Real.sqrt r)⁻¹ x| ≤ 2 * r ^ 10 * |x| ^ 21 := by
  have h := clip_err (U := (Real.sqrt r)⁻¹) (x := x) (inv_pos.mpr (Real.sqrt_pos.mpr hr))
  rw [cap_inv_pow hr] at h
  linarith

private theorem flat_length {X : Type} (b : Observations X) :
    (b.flatMap fun z => [z.2.1, z.2.2]).length = 2 * b.length := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem jointPast_mem {j : ℕ} (x : JointTimes j) (i : Fin j) (flag : Bool) :
    (Sum.inl (some i, flag) : Name (JointName j)) ∈
      (jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) := by
  have hmem : ((x.1 i), (Sum.inl (some i, false) : Name (JointName j)),
      (Sum.inl (some i, true) : Name (JointName j))) ∈ jointPast x.1 := by
    change ((x.1 i), (Sum.inl (some i, false) : Name (JointName j)),
      (Sum.inl (some i, true) : Name (JointName j))) ∈
        List.ofFn (fun k : Fin j => (x.1 k, Sum.inl (some k, false), Sum.inl (some k, true)))
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [List.mem_flatMap]
  refine ⟨_, hmem, ?_⟩
  cases flag <;> simp

private theorem tree_mem {j : ℕ} (x : JointTimes j) (o : JointName j) :
    (Sum.inl o : Name (JointName j)) ∈ (jointTree x).labels := by
  unfold jointTree
  rw [comb_labels]
  obtain ⟨o1, flag⟩ := o
  cases o1 with
  | none => cases flag <;> simp
  | some i =>
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (jointPast_mem x i flag)))

private theorem labels_eq {j : ℕ} (x : JointTimes j) :
    (jointTree x).labels = (active (O := JointName j) ∅).val := by
  have hsub : (active (O := JointName j) ∅).val ≤ (jointTree x).labels := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr ?_
    intro z hz
    have hz' : z ∈ active (O := JointName j) ∅ := Finset.mem_val.mp hz
    rcases z with o | ⟨i, b⟩
    · exact tree_mem x o
    · have h := (active_mark (O := JointName j) ∅ i b).mp hz'
      simp at h
  have hsub2 : (Finset.univ.map (Function.Embedding.inl (α := JointName j)
      (β := ℕ × Bool))) ⊆ active (O := JointName j) ∅ := by
    intro z hz
    obtain ⟨o, -, rfl⟩ := Finset.mem_map.mp hz
    exact active_original _ o
  have hc1 := Finset.card_le_card hsub2
  rw [Finset.card_map, Finset.card_univ] at hc1
  have hact : 2 * j + 2 ≤ (active (O := JointName j) ∅).card := by
    have hcu : Fintype.card (JointName j) = (j + 1) * 2 := by
      simp [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    omega
  have hlab : (jointTree x).labels.card = 2 * j + 2 := by
    unfold jointTree
    rw [comb_labels, Multiset.card_add, Multiset.coe_card, flat_length]
    have hlen : (jointPast x.1).length = j := by
      change (List.ofFn (fun i : Fin j =>
        (x.1 i, Sum.inl (some i, false), Sum.inl (some i, true)))).length = j
      simp
    rw [hlen]
    simp
  have hcard : Multiset.card (jointTree x).labels ≤
      Multiset.card (active (O := JointName j) ∅).val := by
    rw [hlab]
    exact hact
  exact (Multiset.eq_of_le_of_card_le hsub hcard).symm

private theorem ordered_of_domain {D : Trial} {j : ℕ} (τ : JointTimes j)
    (h : τ ∈ jointDomain D j (· < ·)) : (jointTree τ).orderedForks := by
  simp only [jointDomain, Set.mem_ofPred_eq] at h
  obtain ⟨hpw, hmem⟩ := h
  have hlist : (jointPast τ.1).map Prod.fst ++ [τ.2] = List.ofFn τ.1 ++ [τ.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hS : StrictAt 0 (jointTree τ) := by
    unfold jointTree
    rw [comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
    exact (hmem b hb).1.1
  exact hS.2

private theorem size_eq {j : ℕ} (τ : JointTimes j) : (jointTree τ).size = 3 * j + 3 := by
  change (combTree (.inl (none, false)) (.inl (none, true)) τ.2 (jointPast τ.1)).size = _
  rw [comb_size]
  try simp [jointPast]

private def gate {O : Type} (T : CompactTree (Name O)) (A : Labels)
    (U : CompactTree (Name O)) : Prop :=
  ∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∉ T.forkNodes

private noncomputable def gated {P : Parameters} (X : Sample P) {O : Type} [Fintype O] (a b : O)
    (T : CompactTree (Name O)) (G : (O → Configuration X.D.N) → ℝ) (A : Labels)
    (U : CompactTree (Name O)) : ℝ :=
  if gate T A U then endpointCubicTest X.D X.ht.1 X.Q id G (pair a b) A U else 0

private theorem gated_admissible {P : Parameters} (X : Sample P) {O : Type} [Fintype O]
    (a b : O) (T : CompactTree (Name O)) (G : (O → Configuration X.D.N) → ℝ) (A : Labels) :
    Admissible (gated X a b T G A) := by
  obtain ⟨C, hC, hG⟩ := finite_bound G
  refine ⟨fun t => ?_, ⟨cumulantBound A * (C * 2 ^ A.card), by positivity, fun U => ?_⟩⟩
  · have := CompactShape.clockBorel t
    have hset : MeasurableSet {q : clocks t | gate T A (CompactShape.realize t q)} := by
      have e : {q : clocks t | gate T A (CompactShape.realize t q)} =
          ⋂ i ∈ A, (fun q : clocks t =>
            CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
              (CompactShape.realize t q)) ⁻¹' ((T.forkNodes : Set ClockLevel)ᶜ) := by
        ext q
        simp [gate]
      rw [e]
      refine Finset.measurableSet_biInter A fun i _ => ?_
      exact (continuous_sharedLevel _ _ t).measurable
        (T.forkNodes.finite_toSet.measurableSet.compl)
    have he := endpointCubicTest_measurable X.D X.ht.1 X.Q id measurable_id
      (fun (_ : Unit) => G) (fun _ => measurable_const) (pair a b)
      (fun z => (pair_abs a b z).le) A t
    have he' : Measurable (fun q : clocks t =>
        endpointCubicTest X.D X.ht.1 X.Q id G (pair a b) A (CompactShape.realize t q)) :=
      he.comp ((measurable_const (a := ())).prodMk measurable_id)
    exact Measurable.ite hset he' measurable_const
  · unfold gated
    split_ifs
    · exact endpointCubicTest_bound X.D X.ht.1 X.Q id zero_le_two hC (fun x hx => hx) G hG
        (pair a b) (fun z => (pair_abs a b z).le) A U
    · rw [norm_zero]
      positivity

private theorem cubicRun_eq {P : Parameters} (X : Sample P) {O : Type} [Fintype O] (a b : O)
    (G : (O → Configuration X.D.N) → ℝ) (A : Labels) (T : CompactTree (Name O))
    (hT : T.orderedForks) :
    X.cubicRun a b G A T = T.run X.cubicWeights 0 (tags marks A) (gated X a b T G A) := by
  unfold Sample.cubicRun
  apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ hT
  intro U ho _ _
  have hprod : productMoment X.D X.ht.1 G A U =
      endpointProductMoment X.D X.ht.1 id G A U := by
    rw [endpointProductMoment_ordered X.D X.ht.1 id G A U ho]
    rfl
  unfold gated endpointCubicTest gate
  rw [hprod]
  split_ifs <;> rfl

private theorem transport {O : Type} [Fintype O] [Nonempty O] (D : Trial) (n : ℕ)
    (hn : 0 < n) (hN : D.N = n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ q, freeMeasure D {q} = 0) (H : (O → Configuration D.N) → ℝ)
    {T U : CompactTree (Name O)} (ho : T.orderedForks) (hu : U.orderedForks)
    (hT : T.labels = (emptyNames O).val)
    (hU : ∀ x ∈ emptyNames O, U.labels.count x = 1)
    (he : U.trimKeep (fun x => x ∈ emptyNames O) = T.trimKeep (fun x => x ∈ emptyNames O)) :
    U.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => H (old w)) =
      T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => H (old w)) := by
  let Gc : (O → Configuration (n+1)) → ℝ :=
    fun z => H (fun o => castConfiguration hN.symm (z o))
  have hG : Casts D hN Gc H := by
    intro w
    simp only [Gc, Function.comp_apply, castConfiguration_symm]
  have hTe := original_named D hn ht clock hN Gc H hG T ho
  have hUe := original_named D hn ht clock hN Gc H hG U hu
  have hTc : ∀ x ∈ emptyNames O, T.labels.count x = 1 := old_once hT
  have key : original (ofTrial D hn ht clock) D.profile.val Gc U =
      original (ofTrial D hn ht clock) D.profile.val Gc T :=
    common_marginal (ofTrial D hn ht clock) D.profile.val D.profile.property hν
      (emptyNames O) ⟨_, active_original ∅ (Classical.arbitrary O)⟩
      (fun z => Gc (fun o => z (oldName o))) hu ho hU hTc he
  rw [← hUe, ← hTe, key]

private theorem moment_diff {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (G H : (O → Configuration D.N) → ℝ) (A : Labels) (U : CompactTree (Name O)) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ z, |G z - H z| ≤ c * |G z| ^ 21) :
    |productMoment D ht G A U - productMoment D ht H A U| ≤
      2 ^ A.card * c * U.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => |G (old w)| ^ 21) := by
  unfold productMoment CompactTree.namedEval
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  let _ := spinLaw_probability (trialCompleted D ht) D.profile.val D.s (shapeOf U).1 (shapeOf U).2
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
  dsimp only
  have hX : |∏ i ∈ A, markedFluctuation D i U (readName (shapeOf U).1 z)| ≤ 2 ^ A.card := by
    rw [Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => markedFluctuation_abs_le_two D U i _)
  rw [← sub_mul, abs_mul]
  calc |G (old (readName (shapeOf U).1 z)) - H (old (readName (shapeOf U).1 z))| *
        |∏ i ∈ A, markedFluctuation D i U (readName (shapeOf U).1 z)|
      ≤ (c * |G (old (readName (shapeOf U).1 z))| ^ 21) * 2 ^ A.card :=
        mul_le_mul (h _) hX (abs_nonneg _) (by positivity)
    _ = 2 ^ A.card * c * |G (old (readName (shapeOf U).1 z))| ^ 21 := by ring

private theorem gated_diff {P : Parameters} (hnorm : NormalizeStatement) (X : Sample P) {k : ℕ}
    (G : JointTest k X.D.N) (A : Labels) (v : JointTimes k)
    (hT : (jointTree v).orderedForks) {M : ℝ}
    (hM : jointExpect X.D X.ht.1 (jointTree v) (fun w => |G w| ^ 21) ≤ M)
    (U : CompactTree (Name (JointName k))) (hU : U.orderedForks)
    (htrim : U.trimKeep (fun z => z ∈ emptyNames (JointName k)) =
      (jointTree v).trimKeep (fun z => z ∈ emptyNames (JointName k)))
    (hlab : U.labels = ↑(tags (marks (O := JointName k)) A) + (jointTree v).labels) :
    |gated X (none, false) (none, true) (jointTree v) G A U -
      gated X (none, false) (none, true) (jointTree v)
        (fun w => SKUpper.clip X.cubicCap (G w)) A U| ≤
      cumulantBound A * (2 ^ A.card * (2 * X.r ^ 10) * M) := by
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hN; have := X.hn; omega
  have hν : ∀ q, freeMeasure X.D {q} = 0 :=
    (hnorm.1 X.D (X.n - 1) hn hN X.ht X.hc X.mass).2.2.1
  have : Nonempty (JointName k) := ⟨(none, false)⟩
  have hTl : (jointTree v).labels = (emptyNames (JointName k)).val := labels_eq v
  have hUl : U.labels = (active (O := JointName k) A).val := by
    rw [hlab, hTl]
    exact tags_labels A
  have hcU := old_once hUl
  have htr := transport X.D (X.n - 1) hn hN X.ht X.hc hν (fun w => |G w| ^ 21) hT hU hTl hcU htrim
  have hEval : U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
      (fun w => |G (old w)| ^ 21) ≤ M := by
    rw [htr]
    exact hM
  have hEval0 : 0 ≤ U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
      (fun w => |G (old w)| ^ 21) := by
    unfold CompactTree.namedEval
    exact integral_nonneg fun _ => by positivity
  have hM0 : 0 ≤ M := hEval0.trans hEval
  have hp (H : JointTest k X.D.N) :
      endpointProductMoment X.D X.ht.1 id H A U = productMoment X.D X.ht.1 H A U := by
    rw [endpointProductMoment_ordered X.D X.ht.1 id H A U hU]
    rfl
  have hpt : ∀ z, |G z - SKUpper.clip X.cubicCap (G z)| ≤ 2 * X.r ^ 10 * |G z| ^ 21 :=
    fun z => cap_err hr
  have hmd := moment_diff X.D X.ht.1 G (fun w => SKUpper.clip X.cubicCap (G w)) A U
    (by positivity) hpt
  have hsc : |scalarFactor X.Q X.D.profile.val (pair ((none, false) : JointName k) (none, true))
      A U| ≤ cumulantBound A :=
    abs_scalarFactor _ _ _ (fun z => (pair_abs _ _ z).le) _ _
  unfold gated
  split_ifs
  · unfold endpointCubicTest
    rw [hp, hp, ← mul_sub, abs_mul]
    refine mul_le_mul hsc (hmd.trans ?_) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hEval (by positivity)
  · rw [sub_self, abs_zero]
    positivity

private theorem endpoint_bound {P : Parameters} (hnorm : NormalizeStatement) (X : Sample P)
    {k : ℕ} (G : JointTest k X.D.N) (A : Labels) (v : JointTimes k)
    (hv : v ∈ jointDomain X.D k (· < ·)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : jointExpect X.D X.ht.1 (jointTree v) (fun w => |G w| ^ 21) ≤ M) :
    |X.cubicRun (none, false) (none, true) G A (jointTree v) -
      X.cubicRun (none, false) (none, true) (fun w => SKUpper.clip X.cubicCap (G w)) A
        (jointTree v)| ≤
    compactRunEnvelope (1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ)
      (cumulantBound A * (2 ^ A.card * (2 * X.r ^ 10) * M))
      (tags (marks (O := JointName k)) A).length (jointTree v).size := by
  have hT := ordered_of_domain v hv
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  rw [cubicRun_eq X _ _ G A _ hT, cubicRun_eq X _ _ _ A _ hT]
  unfold Sample.cubicWeights
  exact Admissible.run_diff_le (gated_admissible X _ _ _ G A) (gated_admissible X _ _ _ _ A)
    (by positivity) (keep := fun z => z ∈ emptyNames (JointName k))
    (fun z hz => avoids_old A z hz) X.D.s (freeMeasure X.D) 0 (jointTree v) hT
    (fun U hU htrim hlab => gated_diff hnorm X G A v hT hM U hU htrim hlab)

private theorem envelope_le {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) : ∀ (n m : ℕ),
    compactRunEnvelope K C n m ≤ K ^ n * ((m + 2 * n : ℕ) : ℝ) ^ (2 * n) * C
  | 0, m => by simp [compactRunEnvelope]
  | n+1, m => by
    have ih := envelope_le hK hC n (m + 2)
    have hE := compactRunEnvelope_nonneg hK hC n (m + 2)
    have h1 : ((m : ℕ) : ℝ) ≤ ((m + 2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : m + 2 + 2 * n = m + 2 * (n + 1) := by omega
    rw [h2] at ih
    simp only [compactRunEnvelope]
    calc K * (m : ℝ) ^ 2 * compactRunEnvelope K C n (m + 2)
        ≤ K * ((m + 2 * (n + 1) : ℕ) : ℝ) ^ 2 *
            (K ^ n * ((m + 2 * (n + 1) : ℕ) : ℝ) ^ (2 * n) * C) := by gcongr
      _ = K ^ (n + 1) * ((m + 2 * (n + 1) : ℕ) : ℝ) ^ (2 * (n + 1)) * C := by ring

private theorem small_pow {d A : ℕ} {x : ℝ} (hx : Sides.Small d A x) :
    ∀ n : ℕ, Sides.Small d (n * A) (x ^ n)
  | 0 => by simpa using Sides.Small.unit d
  | n+1 => by
    have h := (small_pow hx n).mul hx
    rw [← Nat.succ_mul, ← pow_succ] at h
    exact h

public theorem CubicClip : SKSharp.Low.CubicClipStatement := by
  intro hnorm P D
  refine ⟨⌈(2:ℝ) ^ 33⌉₊ + (12 * 18 + D), ?_⟩
  intro X Z _ μ f j Y A hA
  filter_upwards [Y.valid] with x hx
  obtain ⟨_, _, _, _, _, hpts⟩ := hx
  have ht := hpts (Y.t x) (by simp)
  have hq := hpts (Y.q x) (by simp)
  have hP0 : 0 ≤ Sides.price j D := (Sides.price_pos _ _).le
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hr1 : X.r ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have Et := endpoint_bound hnorm X (Y.G x) A (Y.u x, Y.t x) ht.1 hP0 ht.2
  have Eq := endpoint_bound hnorm X (Y.G x) A (Y.u x, Y.q x) hq.1 hP0 hq.2
  have hlen : (tags (marks (O := JointName Y.k)) A).length = 6 := by
    rw [tags_len (fun _ => rfl) A, hA]
  rw [size_eq, hlen] at Et Eq

  have hmass : (freeMeasure X.D).real univ ≤ 1 := Heat.Spine.freeReal_mass X.D le_rfl
  have hmass0 : 0 ≤ (freeMeasure X.D).real univ := measureReal_nonneg
  have hs : ‖X.D.s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos X.D.floorRange.1]
    linarith [X.D.floorRange.2]
  set K := 1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK4 : K ≤ 4 := by linarith
  have hcb : cumulantBound A = 2 ^ 16 := by
    unfold cumulantBound
    rw [hA]
    norm_num
  set C0 := cumulantBound A * (2 ^ A.card * (2 * X.r ^ 10) * Sides.price j D) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hC0e : C0 = 2 ^ 20 * X.r ^ 10 * Sides.price j D := by
    rw [hC0, hcb, hA]
    ring

  set N : ℝ := ((18 * (j + 1) : ℕ) : ℝ) with hNdef
  have hkj : Y.k ≤ j + 1 := Y.size
  have hNle : ((3 * Y.k + 3 + 2 * 6 : ℕ) : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast (by omega)
  have hN0 : 0 ≤ N := by positivity
  have hB : compactRunEnvelope K C0 6 (3 * Y.k + 3) ≤ 4 ^ 6 * N ^ 12 * C0 := by
    refine (envelope_le hK0 hC00 6 (3 * Y.k + 3)).trans ?_
    have h1 : K ^ 6 ≤ 4 ^ 6 := pow_le_pow_left₀ hK0 hK4 _
    have h2 : ((3 * Y.k + 3 + 2 * 6 : ℕ) : ℝ) ^ (2 * 6) ≤ N ^ 12 :=
      pow_le_pow_left₀ (by positivity) hNle _
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hC00
  have hsm := (Sides.Small.fixed j (by positivity : (0:ℝ) ≤ 2 ^ 33)).mul
    ((small_pow (Sides.Small.of_nat (d := j) (A := 18) (n := 18 * (j + 1)) le_rfl) 12).mul
      (Sides.Small.paid j D))
  have hdiff : Y.diff Y.G A x - Y.diff Y.screen A x =
      (X.cubicRun (none, false) (none, true) (Y.G x) A (jointTree (Y.u x, Y.t x)) -
        X.cubicRun (none, false) (none, true) (fun w => SKUpper.clip X.cubicCap (Y.G x w)) A
          (jointTree (Y.u x, Y.t x))) -
      (X.cubicRun (none, false) (none, true) (Y.G x) A (jointTree (Y.u x, Y.q x)) -
        X.cubicRun (none, false) (none, true) (fun w => SKUpper.clip X.cubicCap (Y.G x w)) A
          (jointTree (Y.u x, Y.q x))) := by
    have hsc : Y.screen x = fun w => SKUpper.clip X.cubicCap (Y.G x w) := rfl
    simp only [CubicScan.diff]
    rw [hsc]
    ring
  have hr10 : X.r ^ 10 ≤ X.r ^ 3 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  rw [hdiff]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 4 ^ 6 * N ^ 12 * C0 + 4 ^ 6 * N ^ 12 * C0 := add_le_add (Et.trans hB) (Eq.trans hB)
    _ = 2 ^ 33 * (N ^ 12 * Sides.price j D) * X.r ^ 10 := by rw [hC0e]; ring
    _ ≤ 2 ^ 33 * (N ^ 12 * Sides.price j D) * X.r ^ 3 :=
        mul_le_mul_of_nonneg_left hr10 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hsm.2 (by positivity)

end SKSharp.Lower.Proofs
