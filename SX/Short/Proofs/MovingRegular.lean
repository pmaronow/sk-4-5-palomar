module
public import SX.Short.Statements.MovingPrices
public import UShortFractionPrice
public import UShortFractionLevel
public import UShortClip
public import EnergyThermalRank

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp SKSharp.UpperFlank QuantitativePaper QuantitativeFollowup
open Heat Heat.Sites Scalar
open scoped Classical Topology ENNReal

noncomputable section

private theorem varianceMap_symm_hc (D : Trial) (hc : WeakClock D) (c : Level) :
    varianceMap D ((trialClockEquiv D hc).symm c) = c := by
  rw [← trialClockEquiv_eq D hc]
  exact (trialClockEquiv D hc).apply_symm_apply c

private theorem kernelLevel_val {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ((kernelLevel y : Level) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hy)

private theorem fraction_level_eq {D : Trial} (g : VarianceClockGeometry D) (hc : WeakClock D)
    {p q : Level} {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    (trialClockEquiv D hc).symm
        (kernelLevel ((varianceMap D p : ℝ) + ((varianceMap D q : ℝ) - varianceMap D p) * θ)) =
      fractionalLevel D g p q (kernelLevel θ) := by
  have hm : StrictMono (varianceMap D) := g.2.2.2.2.1
  apply hm.injective
  rw [varianceMap_symm_hc, fractionalLevel_clock]
  have hp : (varianceMap D p : ℝ) ∈ Icc (0:ℝ) 1 := (varianceMap D p).property
  have hq : (varianceMap D q : ℝ) ∈ Icc (0:ℝ) 1 := (varianceMap D q).property
  have hy : (varianceMap D p : ℝ) + ((varianceMap D q : ℝ) - varianceMap D p) * θ ∈ Icc (0:ℝ) 1 := by
    constructor
    · nlinarith [hθ.1, hθ.2, hp.1, hq.1]
    · nlinarith [hθ.1, hθ.2, hp.2, hq.2]
  apply Subtype.ext
  rw [kernelLevel_val hy]
  have hκ := kernelLevel_val hθ
  simp only [fractionalClock]
  rw [hκ]
  ring

private theorem fraction_identity {D : Trial} (g : VarianceClockGeometry D) (hc : WeakClock D)
    {J : ℕ} (T : ShortTieCharts D) (v : Fin J → Level) (G : JointTest J D.N) (s p q : Level)
    (hpq : (varianceMap D p : ℝ) < varianceMap D q) :
    shortTieVariation D hc T v G s p q / ((varianceMap D q : ℝ) - varianceMap D p) =
      ∫ θ in Ioc (0:ℝ) 1,
        (T.slope J ((v, fractionalLevel D g p q (kernelLevel θ)), G) - T.slope J ((v, s), G)) := by
  have hab : (varianceMap D p : ℝ) < varianceMap D q := hpq
  unfold shortTieVariation
  dsimp only
  rw [← short_interval_average _ hab, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  dsimp only
  rw [fraction_level_eq g hc (Ioc_subset_Icc_self hθ)]

private lemma measurable_snoc_apply {j : ℕ} (i : Fin (j+1)) :
    Measurable (fun x : JointTimes j => (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact measurable_snd
  | cast k =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma ofFn_snoc_eq {j : ℕ} (x : JointTimes j) :
    List.ofFn (Fin.snoc x.1 x.2 : Fin (j+1) → Level) = List.ofFn x.1 ++ [x.2] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma joint_le_iff {j : ℕ} (T : Set Level) (x : JointTimes j) :
    ((List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧ ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T) ↔
      ((∀ i k : Fin (j+1), i < k →
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤ (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
        ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈ T) := by
  rw [← ofFn_snoc_eq, List.pairwise_ofFn, List.forall_mem_ofFn_iff]

private lemma measurableSet_joint_le {j : ℕ} (T : Set Level) (hT : MeasurableSet T) :
    MeasurableSet {x : JointTimes j | (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T} := by
  have hset : {x : JointTimes j | (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T} =
      {x : JointTimes j | (∀ i k : Fin (j+1), i < k →
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤ (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
        ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈ T} := by
    ext x
    exact joint_le_iff T x
  rw [hset, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_snoc_apply i) (measurable_snoc_apply k)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_snoc_apply i hT

private lemma measurableSet_freeOverlap (D : Trial) :
    MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
  isOpen_Ioo.measurableSet.inter
    (Measure.isClosed_support (μ := freeMeasure D)).measurableSet

private lemma measurableSet_domain_le (D : Trial) (j : ℕ) :
    MeasurableSet (jointDomain D j (· ≤ ·)) :=
  measurableSet_joint_le (j := j) _ (measurableSet_freeOverlap D)

private def contSetJ (D : Trial) (J : ℕ) : Set (JointTimes J) :=
  {x : JointTimes J | (List.ofFn x.1).Pairwise (· ≤ ·) ∧
    (∀ p ∈ List.ofFn x.1, p ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      (∀ i : Fin J, x.1 i ≤ x.2) ∧ x.2 < 1}

private lemma measurableSet_contSetJ (D : Trial) (J : ℕ) :
    MeasurableSet (contSetJ D J) := by
  have h1 : {x : JointTimes J | (List.ofFn x.1).Pairwise (· ≤ ·)} =
      {x : JointTimes J | ∀ i k : Fin J, i < k → x.1 i ≤ x.1 k} := by
    ext x
    simp only [mem_ofPred_eq, List.pairwise_ofFn]
  have h2 : {x : JointTimes J | ∀ p ∈ List.ofFn x.1, p ∈ Ioo (0:Level) 1 ∩ freeSupport D} =
      {x : JointTimes J | ∀ i : Fin J, x.1 i ∈ Ioo (0:Level) 1 ∩ freeSupport D} := by
    ext x
    simp only [mem_ofPred_eq, List.forall_mem_ofFn_iff]
  have hset : contSetJ D J =
      {x : JointTimes J | (List.ofFn x.1).Pairwise (· ≤ ·)} ∩
        ({x : JointTimes J | ∀ p ∈ List.ofFn x.1, p ∈ Ioo (0:Level) 1 ∩ freeSupport D} ∩
          ({x : JointTimes J | ∀ i : Fin J, x.1 i ≤ x.2} ∩
            {x : JointTimes J | x.2 < 1})) := by
    ext x
    simp only [contSetJ, mem_ofPred_eq, mem_inter_iff]
  rw [hset]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · rw [h1]
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_fst)
  · rw [h2]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_freeOverlap D).preimage ((measurable_pi_apply i).comp measurable_fst)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  · exact measurableSet_lt measurable_snd measurable_const

private lemma contSetJ_subset (D : Trial) (n : ℕ) :
    contSetJ D (n+1) ⊆ jointContinuation D n (· ≤ ·) := by
  intro x hx
  obtain ⟨hp, hS, hle, hlt⟩ := hx
  exact ⟨hp, hS, hle (Fin.last n), hlt⟩

private lemma continuity_expect (hOT : OrderedTraceStatement) (D : Trial) (m : ℕ) (hm : 0 < m)
    (hN : D.N = m+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hV : VarianceClockMassTransport D) (j : ℕ) :
    ContinuousOn (fun z : JointTimes j × JointTest j D.N => jointExpect D ht.1 (jointTree z.1) z.2)
      (jointDomain D j (· ≤ ·) ×ˢ univ) :=
  (hOT D m hm hN ht hc hV j 3 (Finset.range 4) (by norm_num) (by simp)).2.1

private def expectHat (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) : ℝ :=
  if x ∈ jointDomain D j (· ≤ ·) then jointExpect D ht (jointTree x) G else 0

private lemma measurable_expectHat (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (hcont : ContinuousOn
      (fun z : JointTimes j × JointTest j D.N => jointExpect D ht (jointTree z.1) z.2)
      (jointDomain D j (· ≤ ·) ×ˢ univ)) :
    Measurable (fun p : JointTimes j × JointTest j D.N => expectHat D ht p.1 p.2) := by
  have hm := hcont.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
    ((measurableSet_domain_le D j).prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases hp : p.1 ∈ jointDomain D j (· ≤ ·)
  · simp [expectHat, Set.piecewise, hp]
  · simp [expectHat, Set.piecewise, hp]

private def gStep {D : Trial} {h : ℕ} (E : JointTimes h → JointTest h D.N → ℝ) (seed : ℕ)
    (clipped : Bool) (H W : ℝ) (x : JointTimes h) (G : JointTest h D.N) (i : Fin h) :
    JointTest h D.N :=
  fun w => (G w - (if i.val < seed then 0 else E x G)) *
    shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
      (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))

private def gFold {D : Trial} {h : ℕ} (E : JointTimes h → JointTest h D.N → ℝ) (seed : ℕ)
    (clipped : Bool) (H W : ℝ) (x : JointTimes h) : JointTest h D.N :=
  (List.finRange h).foldl (fun G i => gStep E seed clipped H W x G i) (fun _ => 1)

private lemma measurable_growthSlot {D : Trial} (hρ : 0 < D.ρ) (H W : ℝ) (cl : Bool) :
    Measurable (fun p : Level × ℝ => shortGrowthSlot D H W cl p.1 p.2) := by
  cases cl
  · simp only [shortGrowthSlot, Bool.false_eq_true, ite_false]
    exact (measurable_snd).div_const W
  · simp only [shortGrowthSlot, ite_true]
    have hclip : Measurable (fun u : ℝ => SKUpper.clip H u) := by
      unfold SKUpper.clip
      fun_prop
    exact ((hclip.comp measurable_snd).sub
      ((clipMeanAt_measurable D hρ H).comp measurable_fst)).div_const H

private lemma gStep_measurable {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (i : Fin h)
    (A : JointTimes h → JointTest h D.N) (hA : ∀ w, Measurable (fun x => A x w))
    (w : JointName h → Configuration D.N) :
    Measurable (fun x => gStep E seed clipped H W x (A x) i w) := by
  have hAm : Measurable A := measurable_pi_iff.mpr hA
  have hMean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hq : Measurable (fun x : JointTimes h => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable (fun x : JointTimes h =>
      overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)) :=
    measurable_const.sub (hMean.comp hq)
  have hslot : Measurable (fun x : JointTimes h =>
      shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
        (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))) :=
    (measurable_growthSlot hρ H W (clipped && decide (i.val = 0))).comp (hq.prodMk hu)
  unfold gStep
  by_cases hi : i.val < seed
  · simp only [hi, ite_true, sub_zero]
    exact (hA w).mul hslot
  · simp only [hi, ite_false]
    exact ((hA w).sub (hE.comp (measurable_id.prodMk hAm))).mul hslot

private lemma gFold_measurable_aux {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (L : List (Fin h)) :
    ∀ (A : JointTimes h → JointTest h D.N), (∀ w, Measurable (fun x => A x w)) →
      ∀ w, Measurable (fun x => L.foldl (fun G i => gStep E seed clipped H W x G i) (A x) w) := by
  induction L with
  | nil =>
    intro A hA w
    exact hA w
  | cons i L ih =>
    intro A hA w
    have hA' : ∀ w', Measurable (fun x => gStep E seed clipped H W x (A x) i w') :=
      fun w' => gStep_measurable hρ E hE seed clipped H W i A hA w'
    simp only [List.foldl_cons]
    exact ih (fun x => gStep E seed clipped H W x (A x) i) hA' w

private lemma gFold_measurable {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) :
    Measurable (fun x => gFold E seed clipped H W x) := by
  refine measurable_pi_iff.mpr fun w => ?_
  exact gFold_measurable_aux hρ E hE seed clipped H W (List.finRange h) (fun _ => fun _ => 1)
    (fun _ => measurable_const) w

private lemma foldl_gStep_congr {D : Trial} {h : ℕ} (E1 E2 : JointTimes h → JointTest h D.N → ℝ)
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (x : JointTimes h)
    (hE : ∀ G, E1 x G = E2 x G) (L : List (Fin h)) (t : JointTest h D.N) :
    L.foldl (fun G i => gStep E1 seed clipped H W x G i) t =
      L.foldl (fun G i => gStep E2 seed clipped H W x G i) t := by
  induction L generalizing t with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    have : gStep E1 seed clipped H W x t i = gStep E2 seed clipped H W x t i := by
      unfold gStep
      simp only [hE]
    rw [this]
    exact ih _

private lemma growth_fst_fold {D : Trial} (ht : 0 < D.ρ) {h n : ℕ} (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) (l : List (Fin h))
    (t : JointTest h D.N × JointTest h n × (Sample D → ℝ)) :
    (l.foldl (fun (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) =>
      let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
      (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)),
       fun w => (a.2.1 w - c) * SKUpper.clip L (shortGrowthSlot D H W
          (clipped && decide (i.val = 0)) (x.1 i)
          (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))),
       fun p => (a.2.2 p - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (rawPlanted D (x.1 i) p))) t).1 =
      l.foldl (fun G i => gStep (fun y G' => jointExpect D ht (jointTree y) G') seed clipped H W x G i)
        t.1 := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    exact ih _

private lemma shortGrowth_fst_eq {D : Trial} (ht : 0 < D.ρ) {h n : ℕ} (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) (w : JointName h → Configuration D.N) :
    (shortGrowthViews D ht x n seed clipped false H W L).1 w =
      gFold (fun y G => jointExpect D ht (jointTree y) G) seed clipped H W x w := by
  unfold shortGrowthViews
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  rw [growth_fst_fold ht x seed clipped H W L (List.finRange h)]
  rfl

private lemma gFold_expectHat {D : Trial} (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h)
    (hx : x ∈ jointDomain D h (· ≤ ·)) (seed : ℕ) (clipped : Bool) (H W : ℝ) :
    gFold (expectHat D ht) seed clipped H W x =
      gFold (fun y G => jointExpect D ht (jointTree y) G) seed clipped H W x := by
  unfold gFold
  apply foldl_gStep_congr
  intro G
  simp [expectHat, hx]

private lemma abs_integral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (S : Set α)
    (g h : α → ℝ) (c b : ℝ) (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c) (hh : ∀ y, |h y| ≤ b) :
    |∫ y in S, g y * h y ∂μ| ≤ c * b * (μ.restrict S).real univ := by
  have hbd : ∀ᵐ y ∂(μ.restrict S), ‖g y * h y‖ ≤ c * b :=
    ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg y) (hh y) (abs_nonneg _) hc
  have h1 := norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at h1
  exact h1

private lemma exists_measurable_good {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {P : Z → Prop} (h : ∀ᵐ z ∂μ, P z) :
    ∃ G : Set Z, MeasurableSet G ∧ μ Gᶜ = 0 ∧ ∀ z ∈ G, P z := by
  have h0 : μ {z | ¬ P z} = 0 := ae_iff.mp h
  refine ⟨(toMeasurable μ {z | ¬ P z})ᶜ, (measurableSet_toMeasurable μ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact h0
  · intro z hz
    by_contra hP
    exact hz (subset_toMeasurable μ _ hP)

private lemma measurable_slope_hat {D : Trial} {m : ℕ} (hm : 0 < m)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (T : ShortTieCharts D)
    (hR : ShortTieReady D m hm ht hc T) {J n : ℕ} (hJ : J = n+1) :
    Measurable ((contSetJ D J ×ˢ (univ : Set (JointTest J D.N))).piecewise
      (fun p : JointTimes J × JointTest J D.N => T.slope J p) (fun _ => (0:ℝ))) := by
  subst hJ
  have hsl : ContinuousOn (fun p : JointTimes (n+1) × JointTest (n+1) D.N => T.slope (n+1) p)
      (jointContinuation D n (· ≤ ·) ×ˢ univ) := (hR n).2.2.2.2.1
  have hc2 : ContinuousOn (fun p : JointTimes (n+1) × JointTest (n+1) D.N => T.slope (n+1) p)
      (contSetJ D (n+1) ×ˢ univ) :=
    hsl.mono (prod_mono (contSetJ_subset D n) subset_rfl)
  exact hc2.measurable_piecewise continuousOn_const
    ((measurableSet_contSetJ D (n+1)).prod MeasurableSet.univ)

private lemma abs_le_of_mem_Icc_sqrt {y : ℝ} (hy : y ∈ Icc (0:ℝ) 4) :
    Real.sqrt y ≤ 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hy.2

private lemma delta_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (m : ℕ) (z : Z) :
    u.δ m z = (varianceMap x.D (u.p m true z) : ℝ) - (varianceMap x.D (u.p m false z) : ℝ) := by
  simp only [ShortRun.δ, shortClockGap, ShortRun.p, Function.comp_apply, upperChoiceShift,
    Bool.false_eq_true, ite_false, ite_true, one_mul]

private def boundK (s : ShortScope) {n : ℕ} (x : ShortCase s n) (Bp SP S0 : ℝ) (J : ℕ) : ℝ :=
  Motion.C s * (2*Bp) * (2*x.v) + |SP| * (1+Bp) * S0 * (|x.r^(7/5:ℝ)| + 2*(J:ℝ))

private lemma diff_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] [IsFiniteMeasure (freeMeasure x.D)]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (j k0 k1 : ℕ)
    (hsm : ∀ (h : ℕ) (d : MovingProbe f h), d.smoothAt k0)
    (hcol : ∀ (h : ℕ) (d : MovingProbe f h), movingColumn d k1)
    (hw : ∀ y, |Motion.weight x y| ≤ 1) (hbandMass : (Motion.band x).real univ ≤ 2 * x.v)
    (z : Z) (hdom : u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hlast : ∃ i, u.base w z = u.past w z i)
    (hign : shortTieIgnores x.D (u.raw f w z))
    (hprice : Motion.rms u f w z ≤ Sides.price w.length j)
    (hint : ∀ θ, u.base w z ≤ Motion.cut u w θ z ∧ Motion.cut u w θ z < 1 ∧
      (varianceMap x.D (Motion.cut u w θ z) : ℝ) - varianceMap x.D (u.base w z) ≤ Motion.span u w ∧
      (freeMeasure x.D).restrict (Ioo (u.base w z) (Motion.cut u w θ z)) =
        (Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z)))
    (hmono : ∀ θ, varianceMap x.D (u.base w z) ≤ varianceMap x.D (Motion.cut u w θ z))
    (θ : ℝ) :
    |Motion.diff u f w z θ| ≤ boundK s x (Sides.price w.length j) (Sides.price (u.len w) k0)
      (Motion.span u w) (u.len w) := by
  obtain ⟨i0, hi0⟩ := hlast
  let dz : MovingProbe f (u.len w) :=
    { v := u.past w z, t := u.base w z, chart := hdom, last := ⟨i0, hi0.symm⟩,
      G := u.raw f w z, ignores := hign }
  have hS := hsm (u.len w) dz
  unfold MovingProbe.smoothAt at hS
  set c := Motion.cut u w θ z with hc_def
  obtain ⟨hbc, hb1, hvs, hfr⟩ := hint θ
  have hq := hS c ⟨hbc, hb1⟩
  have hd : Motion.diff u f w z θ = (dz.slope c - dz.slope dz.t - dz.jump c) + dz.jump c := by
    rw [sub_add_cancel]
    rfl
  have hsz : dz.size = Motion.rms u f w z := by
    unfold Motion.rms MovingProbe.size
    split_ifs
    rfl
  have hsz0 : 0 ≤ dz.size := by
    unfold MovingProbe.size
    exact Real.sqrt_nonneg _
  have hBp0 : 0 ≤ Sides.price w.length j := le_trans hsz0 (hsz ▸ hprice)
  have hsizeB : dz.size ≤ Sides.price w.length j := hsz ▸ hprice

  have hCpos : 0 < Motion.C s := by unfold Motion.C; positivity
  have hg : ∀ y, |trialKernelJumpWeight x.D (blend x.D) y| ≤ Motion.C s := by
    intro y
    have h1 : Motion.weight x y = trialKernelJumpWeight x.D (blend x.D) y / Motion.C s := rfl
    have h2 := hw y
    rw [h1, abs_div, abs_of_pos hCpos, div_le_one hCpos] at h2
    exact h2
  have hh : ∀ y, |dz.pair y| ≤ 2 * Sides.price w.length j := by
    intro y
    have h1 := (hcol (u.len w) dz).2.2.2.1 y
    linarith
  have : IsFiniteMeasure (Motion.band x) := by
    unfold Motion.band
    infer_instance
  have hmeas : ((freeMeasure x.D).restrict (Ioo (u.base w z) c)).real univ ≤ 2 * x.v := by
    calc ((freeMeasure x.D).restrict (Ioo (u.base w z) c)).real univ
        = ((Motion.band x).restrict (Ioo (u.base w z) c)).real univ := by rw [hfr]
      _ = (Motion.band x).real (Ioo (u.base w z) c) := by
          simp only [Measure.real, Measure.restrict_apply_univ]
      _ ≤ (Motion.band x).real univ := measureReal_mono (subset_univ _)
      _ ≤ 2 * x.v := hbandMass
  have hJ0 := abs_integral_mul_le (freeMeasure x.D) (Ioo (u.base w z) c)
    (fun y => trialKernelJumpWeight x.D (blend x.D) y) (fun y => dz.pair y)
    (Motion.C s) (2 * Sides.price w.length j) hCpos.le hg hh
  have hjump : |dz.jump c| ≤ Motion.C s * (2 * Sides.price w.length j) * (2 * x.v) := by
    have hJeq : dz.jump c = ∫ y in Ioo (u.base w z) c,
        (fun y => trialKernelJumpWeight x.D (blend x.D) y) y * (fun y => dz.pair y) y
          ∂freeMeasure x.D := rfl
    rw [hJeq]
    have hnn : 0 ≤ Motion.C s * (2 * Sides.price w.length j) := by
      exact mul_nonneg hCpos.le (by linarith)
    exact hJ0.trans (mul_le_mul_of_nonneg_left hmeas hnn)

  have hpr : |dz.price k0| ≤ |Sides.price (u.len w) k0| * (1 + Sides.price w.length j) := by
    unfold MovingProbe.price
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + dz.size)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsp : |dz.span c| ≤ Motion.span u w := by
    have hmr : (varianceMap x.D (u.base w z) : ℝ) ≤ (varianceMap x.D c : ℝ) := hmono θ
    unfold MovingProbe.span
    rw [abs_of_nonneg (by linarith [hmr])]
    exact hvs
  have harm : |dz.arm| ≤ |x.r^(7/5:ℝ)| + 2 * (u.len w : ℝ) := by
    unfold MovingProbe.arm
    have hterm : ∀ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i)) ≤ 2 :=
      fun i => abs_le_of_mem_Icc_sqrt (Energy.physicalThermalSquare_mem x.D (dz.v i))
    have hsum : ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i)) ≤
        2 * (u.len w : ℝ) := by
      calc ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i))
          ≤ ∑ _i : Fin (u.len w), (2:ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * (u.len w : ℝ) := by simp [mul_comm]
    have hsum0 : 0 ≤ ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i)) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have habs : |x.r^(7/5:ℝ) + ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i))|
        ≤ |x.r^(7/5:ℝ)| + 2 * (u.len w : ℝ) := by
      calc _ ≤ |x.r^(7/5:ℝ)| + |∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i))| :=
            abs_add_le _ _
        _ = |x.r^(7/5:ℝ)| + ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (dz.v i)) := by
            rw [abs_of_nonneg hsum0]
        _ ≤ _ := by linarith
    exact habs
  have hprod : |dz.price k0 * dz.span c * dz.arm| ≤
      |Sides.price (u.len w) k0| * (1 + Sides.price w.length j) * Motion.span u w *
        (|x.r^(7/5:ℝ)| + 2 * (u.len w : ℝ)) := by
    rw [abs_mul, abs_mul]
    have hS0 : 0 ≤ Motion.span u w := le_trans (abs_nonneg _) hsp
    have hA0 : 0 ≤ |x.r^(7/5:ℝ)| + 2 * (u.len w : ℝ) := by positivity
    have hP0 : 0 ≤ |Sides.price (u.len w) k0| * (1 + Sides.price w.length j) :=
      mul_nonneg (abs_nonneg _) (by linarith)
    have h1 : |dz.price k0| * |dz.span c| ≤
        |Sides.price (u.len w) k0| * (1 + Sides.price w.length j) * Motion.span u w :=
      mul_le_mul hpr hsp (abs_nonneg _) hP0
    exact mul_le_mul h1 harm (abs_nonneg _) (mul_nonneg hP0 hS0)

  have hfinal : |Motion.diff u f w z θ| ≤ |dz.slope c - dz.slope dz.t - dz.jump c| + |dz.jump c| := by
    rw [hd]
    exact abs_add_le _ _
  have hsmooth : |dz.slope c - dz.slope dz.t - dz.jump c| ≤
      |Sides.price (u.len w) k0| * (1 + Sides.price w.length j) * Motion.span u w *
        (|x.r^(7/5:ℝ)| + 2 * (u.len w : ℝ)) :=
    (hq.trans (le_abs_self _)).trans hprod
  unfold boundK
  linarith [hfinal, hsmooth, hjump]

private lemma delta_pos {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (z : Z)
    (hδ : upperShift x.r x.A w.length ≤ u.δ w.length z) : 0 < u.δ w.length z := by
  have hr : 0 < x.r := radius_pos (n := x.D.N) (by have := f.size; omega)
  have hA : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hup : 0 < upperShift x.r x.A w.length := by
    unfold upperShift
    exact mul_pos (mul_pos hr (pow_pos hA _)) (pow_pos two_pos _)
  linarith

private lemma joint_dom_parts {D : Trial} {j : ℕ} {x : JointTimes j}
    (h : x ∈ jointDomain D j (· ≤ ·)) :
    (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := h

private lemma regular_of {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (hOT : OrderedTraceStatement) (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : History.Word) (j k0 k1 : ℕ)
    (hsm : ∀ (h : ℕ) (d : MovingProbe f h), d.smoothAt k0)
    (hcol : ∀ (h : ℕ) (d : MovingProbe f h), movingColumn d k1)
    (hch : u.Marks w ∧ u.Stage w) (hgeo : Motion.Geometry u w j) (hraw : Motion.Raw u f w j)
    (k : ℕ) : Motion.regular u f w k := by
  have hfin : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have := hu.listFinite
  have hΘ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨hMarks, hStage⟩ := hch
  obtain ⟨-, -, hpastM, hbaseM, hMae⟩ := hMarks
  have hStage' := hStage
  unfold ShortRun.Stage at hStage'
  obtain ⟨hpM, -, hSae⟩ := hStage'
  have hpM' : ∀ b, Measurable (u.p w.length b) := fun b => (hpM b).1

  obtain ⟨G, hGm, hGμ, hG⟩ := exists_measurable_good
    (hMae.and (hSae.and (hgeo.interval.and (hraw.ignores.and hraw.price))))
  have hGae : ∀ᵐ z ∂u.χ, z ∈ G := by
    rw [ae_iff]
    exact hGμ
  have hdomG : ∀ z ∈ G, u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    fun z hz => (hG z hz).1.1
  have hlastG : ∀ z ∈ G, ∃ i, u.base w z = u.past w z i := fun z hz => (hG z hz).1.2.1
  have hleG : ∀ z ∈ G, ∀ i, u.past w z i ≤ u.base w z := fun z hz => (hG z hz).1.2.2
  have hδG : ∀ z ∈ G, upperShift x.r x.A w.length ≤ u.δ w.length z :=
    fun z hz => (hG z hz).2.1.1
  have hintG : ∀ z ∈ G, ∀ θ, u.base w z ≤ Motion.cut u w θ z ∧ Motion.cut u w θ z < 1 ∧
      (varianceMap x.D (Motion.cut u w θ z) : ℝ) - varianceMap x.D (u.base w z) ≤
        Motion.span u w ∧
      (freeMeasure x.D).restrict (Ioo (u.base w z) (Motion.cut u w θ z)) =
        (Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z)) :=
    fun z hz θ => ⟨((hG z hz).2.2.1 θ).1, ((hG z hz).2.2.1 θ).2.1,
      ((hG z hz).2.2.1 θ).2.2.1, ((hG z hz).2.2.1 θ).2.2.2.2⟩
  have hignG : ∀ z ∈ G, shortTieIgnores x.D (u.raw f w z) := fun z hz => (hG z hz).2.2.2.1
  have hpriceG : ∀ z ∈ G, Motion.rms u f w z ≤ Sides.price w.length j :=
    fun z hz => (hG z hz).2.2.2.2
  have hVmono : Monotone (varianceMap x.D) := (x.geometry.2.1).2.2.2.2.1.monotone
  have hmonoG : ∀ z ∈ G, ∀ θ, varianceMap x.D (u.base w z) ≤
      varianceMap x.D (Motion.cut u w θ z) :=
    fun z hz θ => hVmono (hintG z hz θ).1
  have hwG : ∀ y, |Motion.weight x y| ≤ 1 := hgeo.weights.2
  have hbandMass : (Motion.band x).real univ ≤ 2 * x.v := hgeo.bandMass

  have hbound : ∀ z ∈ G, ∀ θ, |Motion.diff u f w z θ| ≤
      boundK s x (Sides.price w.length j) (Sides.price (u.len w) k0) (Motion.span u w) (u.len w) :=
    fun z hz θ => diff_bound u f w j k0 k1 hsm hcol hwG hbandMass z (hdomG z hz)
      (hlastG z hz) (hignG z hz) (hpriceG z hz) (hintG z hz) (hmonoG z hz) θ

  have hV : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hcont := continuity_expect hOT x.D f.m f.hm f.size f.ht f.hc hV (u.len w)
  have hE := measurable_expectHat x.D f.ht.1 hcont
  have hpastP : Measurable (fun z => u.past w z) := measurable_pi_iff.mpr hpastM
  have hlower : Measurable (u.lower w) := hpastP.prodMk hbaseM
  obtain ⟨rawH, hrawH_def⟩ : ∃ g : Z → JointTest (u.len w) x.D.N,
      g = fun z => gFold (expectHat x.D f.ht.1) u.seed u.clip x.H x.W (u.lower w z) :=
    ⟨_, rfl⟩
  have hrawH : Measurable rawH := by
    rw [hrawH_def]
    exact (gFold_measurable f.ht.1 (expectHat x.D f.ht.1) hE u.seed u.clip x.H x.W).comp hlower
  have hraw_eq : ∀ z ∈ G, rawH z = u.raw f w z := by
    intro z hz
    rw [hrawH_def]
    funext w'
    show gFold (expectHat x.D f.ht.1) u.seed u.clip x.H x.W (u.lower w z) w' = _
    unfold ShortRun.raw
    rw [shortGrowth_fst_eq, gFold_expectHat f.ht.1 _ (hdomG z hz)]
  have hJpos : 0 < u.len w := by
    have : 1 ≤ u.seed := by
      unfold ShortRun.seed
      split_ifs <;> norm_num
    unfold ShortRun.len
    omega
  obtain ⟨n', hn'⟩ : ∃ n', u.len w = n' + 1 := ⟨u.len w - 1, by omega⟩
  have hsl0 := measurable_slope_hat (J := u.len w) (n := n') f.hm f.ht f.hc f.T f.ready hn'
  obtain ⟨sl, hslE⟩ : ∃ g : JointTimes (u.len w) × JointTest (u.len w) x.D.N → ℝ,
      g = (contSetJ x.D (u.len w) ×ˢ (univ : Set (JointTest (u.len w) x.D.N))).piecewise
        (fun p => f.T.slope (u.len w) p) (fun _ => (0:ℝ)) := ⟨_, rfl⟩
  have hsl : Measurable sl := hslE ▸ hsl0
  have hcutM : Measurable (fun q : Z × ℝ => Motion.cut u w q.2 q.1) :=
    fractionalLevel_measurable x.D x.geometry.2.1 ((hpM' false).comp measurable_fst)
      ((hpM' true).comp measurable_fst) (continuous_projIcc.measurable.comp measurable_snd)
  have hpastP2 : Measurable (fun q : Z × ℝ => u.past w q.1) := hpastP.comp measurable_fst
  have hA : Measurable (fun q : Z × ℝ =>
      ((u.past w q.1, Motion.cut u w q.2 q.1), rawH q.1)) :=
    (hpastP2.prodMk hcutM).prodMk (hrawH.comp measurable_fst)
  have hB : Measurable (fun q : Z × ℝ => ((u.past w q.1, u.base w q.1), rawH q.1)) :=
    (hpastP2.prodMk (hbaseM.comp measurable_fst)).prodMk (hrawH.comp measurable_fst)
  obtain ⟨diffH, hdiffH_def⟩ : ∃ g : Z × ℝ → ℝ, g = fun q =>
      sl ((u.past w q.1, Motion.cut u w q.2 q.1), rawH q.1) -
        sl ((u.past w q.1, u.base w q.1), rawH q.1) := ⟨_, rfl⟩
  have hdiffM : Measurable diffH := by
    rw [hdiffH_def]
    exact (hsl.comp hA).sub (hsl.comp hB)

  have hmemPast : ∀ z ∈ G, ∀ q : Level, u.base w z ≤ q → q < 1 →
      (u.past w z, q) ∈ contSetJ x.D (u.len w) := by
    intro z hz q hbq hq1
    obtain ⟨hp, hS⟩ := joint_dom_parts (hdomG z hz)
    refine ⟨?_, ?_, ?_, hq1⟩
    · exact List.Pairwise.sublist (List.sublist_append_left _ _) hp
    · intro p hpm
      exact hS p (List.mem_append_left _ hpm)
    · intro i
      exact (hleG z hz i).trans hbq
  have hslice : ∀ z ∈ G, ∀ θ, sl ((u.past w z, Motion.cut u w θ z), rawH z) =
      f.T.slope (u.len w) ((u.past w z, Motion.cut u w θ z), rawH z) := by
    intro z hz θ
    rw [hslE]
    exact Set.piecewise_eq_of_mem _ _ _
      ⟨hmemPast z hz _ (hintG z hz θ).1 (hintG z hz θ).2.1, Set.mem_univ _⟩
  have hslice0 : ∀ z ∈ G, sl ((u.past w z, u.base w z), rawH z) =
      f.T.slope (u.len w) ((u.past w z, u.base w z), rawH z) := by
    intro z hz
    rw [hslE]
    exact Set.piecewise_eq_of_mem _ _ _
      ⟨hmemPast z hz _ le_rfl (lt_of_le_of_lt (hintG z hz 0).1 (hintG z hz 0).2.1),
        Set.mem_univ _⟩
  have hdiffEq : ∀ z ∈ G, ∀ θ, diffH (z, θ) = Motion.diff u f w z θ := by
    intro z hz θ
    rw [hdiffH_def]
    show sl ((u.past w z, Motion.cut u w θ z), rawH z) -
        sl ((u.past w z, u.base w z), rawH z) = _
    rw [hslice z hz θ, hslice0 z hz, hraw_eq z hz]
    rfl

  have hmovEq : ∀ z ∈ G, u.moving f w z = ∫ θ in Ioc (0:ℝ) 1, Motion.diff u f w z θ := by
    intro z hz
    have hδpos := delta_pos u f w z (hδG z hz)
    have hpq : (varianceMap x.D (u.p w.length false z) : ℝ) <
        varianceMap x.D (u.p w.length true z) := by
      have := delta_eq u w.length z
      linarith
    unfold ShortRun.moving
    rw [delta_eq u w.length z, fraction_identity x.geometry.2.1 f.hc f.T (u.past w z)
      (u.raw f w z) (u.base w z) (u.p w.length false z) (u.p w.length true z) hpq]
    rfl

  have hΘprod : ∀ᵐ p ∂(u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))), p.1 ∈ G :=
    (Measure.quasiMeasurePreserving_fst).ae hGae
  have hbdP : ∀ᵐ p ∂(u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))),
      ‖diffH p‖ ≤ boundK s x (Sides.price w.length j) (Sides.price (u.len w) k0)
        (Motion.span u w) (u.len w) := by
    filter_upwards [hΘprod] with p hp
    rw [Real.norm_eq_abs, show p = (p.1, p.2) from rfl, hdiffEq p.1 hp p.2]
    exact hbound p.1 hp p.2
  have intP : Integrable diffH (u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    Integrable.mono' (integrable_const _) hdiffM.aestronglyMeasurable hbdP
  have hPE : diffH =ᵐ[u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))]
      Function.uncurry (Motion.diff u f w) := by
    filter_upwards [hΘprod] with p hp
    exact hdiffEq p.1 hp p.2
  unfold Motion.regular
  refine ⟨intP.congr hPE, fun θ => ?_, hGae.mono fun z hz => hmovEq z hz⟩
  have hsecM : Measurable (fun z => diffH (z, θ)) :=
    hdiffM.comp (measurable_id.prodMk measurable_const)
  have hsecB : ∀ᵐ z ∂u.χ, ‖diffH (z, θ)‖ ≤ boundK s x (Sides.price w.length j)
      (Sides.price (u.len w) k0) (Motion.span u w) (u.len w) := by
    filter_upwards [hGae] with z hz
    rw [Real.norm_eq_abs, hdiffEq z hz θ]
    exact hbound z hz θ
  have hsecI : Integrable (fun z => diffH (z, θ)) u.χ :=
    Integrable.mono' (integrable_const _) hsecM.aestronglyMeasurable hsecB
  exact hsecI.congr (hGae.mono fun z hz => hdiffEq z hz θ)

end

public theorem MovingRegular : SKSharp.MovingRegularStatement := by
  intro hE hCol hSm Z _ s j
  obtain ⟨k0, hk0⟩ := (hSm s).exists
  obtain ⟨k1, hk1⟩ := (hCol s).exists
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [hk0, hk1] with n hn0 hn1
  intro x _ u hu f w _ hcore
  exact regular_of hE.2.2.2.2 u hu f w j k0 k1 (fun h d => hn0 x f h d)
    (fun h d => hn1 x f h d) hcore.1 hcore.2.1 hcore.2.2 k

end SKSharp.Short.Proofs
