module
public import SKUpper.Assemblies.VI.ReservedSourceBoundsV4
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Marked.ComparisonJetPair
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper QuantitativeFollowup

private theorem realIntegral_abs_le_of_prob {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {M : ℝ}
    (h : ∀ x, |F x| ≤ M) : |∫ x, F x ∂μ| ≤ M := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ) (f := F)
    (C := M) (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

private theorem responseScalarRow_admissibleV4 (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : AdmissibleRow (responseScalarRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass.2.1,
    fun _ => le_rfl, fun _ => ?_⟩
  have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  refine ⟨by simp [responseScalarRow], fun _ _ h => mul_le_mul_of_nonneg_left h clock.2.2.1.le, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩

private theorem scalarMoment_abs_leV4 (D : Trial) (hrow : RowKernelStatement)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    |scalarPairMoment D X left right B| ≤ 1 := by
  let G := X.history.original
  have hraw := (hrow 1 (responseScalarRow D) (responseScalarRow_admissibleV4 D clock mass)).2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, mono, zero, one, _⟩ := clock
  let _ : IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) :=
    hraw G.depth _ G.tree (by simp [G.schedule.2.1, one]) (mono.monotone.comp_antitone G.schedule.1)
      (by simp [G.schedule.2.2, zero])
  unfold scalarPairMoment
  apply realIntegral_abs_le_of_prob
  intro z
  rw [Finset.abs_prod]
  simp [abs_mul, Paper.abs_spinSign]

private theorem scalarCumulant_abs_leV4 (D : Trial) (hrow : RowKernelStatement)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (l r : Fin k) :
    |scalarSourceCumulant D X l r| ≤ 6 := by
  let m := scalarPairMoment D X l r
  have hm (A : Finset (Fin 3)) : |m A| ≤ 1 := scalarMoment_abs_leV4 D hrow clock mass X l r A
  have hp (A B : Finset (Fin 3)) : |m A * m B| ≤ 1 := by
    rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hm A) (hm B) (abs_nonneg _) zero_le_one
  have ht : |2 * m {0} * m {1} * m {2}| ≤ 2 := by
    rw [mul_assoc (2 * m {0}) (m {1}) (m {2}), mul_assoc 2 (m {0})]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
    have h : |m {0}| * |m {1} * m {2}| ≤ 1 * 1 :=
      mul_le_mul (hm _) (hp _ _) (abs_nonneg _) zero_le_one
    linarith
  change |m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} - m {2} * m {0,1} +
    2 * m {0} * m {1} * m {2}| ≤ 6
  calc
    _ ≤ |m {0,1,2}| + |m {0} * m {1,2}| + |m {1} * m {0,2}| + |m {2} * m {0,1}| +
        |2 * m {0} * m {1} * m {2}| := by
      apply (abs_add_le _ _).trans
      gcongr
      apply (abs_sub _ _).trans
      gcongr
      apply (abs_sub _ _).trans
      gcongr
      exact abs_sub _ _
    _ ≤ _ := by linarith [hm {0,1,2}, hp {0} {1,2}, hp {1} {0,2}, hp {2} {0,1}]

private theorem enteringSelf_mem_unitV4 (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : enteringSelf D q g x ∈ Icc (0 : ℝ) 1 := by
  let G := vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0) (WithLp.toLp 2 x)
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hG := norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (g,0) (WithLp.toLp 2 x)
  change (∑ i, (G i)^2) / (D.N : ℝ) ∈ Icc (0 : ℝ) 1
  refine ⟨by positivity, (div_le_one hn).2 ?_⟩
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hG |>.trans_eq (Real.sq_sqrt hn.le)

private theorem physicalPairPart_abs_leV4 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (g : Couplings D.N) (σ : Fin k → Configuration D.N)
    (x : Fin D.N → ℝ) (p : OverlapPart) : |physicalPairPart D G ab g σ x p| ≤ 2 := by
  have hm := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) (pairMeet G ab)
  change expectedSelfOverlap D (pairMeet G ab) ∈ Icc (0 : ℝ) 1 at hm
  have hS := enteringSelf_mem_unitV4 D (pairMeet G ab) g x
  cases p
  · change |enteringSelf D (pairMeet G ab) g x - expectedSelfOverlap D (pairMeet G ab)| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hS.1, abs_of_nonneg hm.1]; linarith [hS.2, hm.2])
  · change |overlap D.N (σ ab.1) (σ ab.2) - enteringSelf D (pairMeet G ab) g x| ≤ 2
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hS.1]
      linarith [Marked.comparison_abs_overlap_le (σ ab.1) (σ ab.2), hS.2])

private theorem clip_abs_le_oneV4 (D : Trial) (x : ℝ) : |clip (endpointWidth D.N) x| ≤ 1 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hb : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (by positivity) _
  have hb' : endpointWidth D.N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hclip : |clip (endpointWidth D.N) x| ≤ endpointWidth D.N := by
    rw [clip, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact hclip.trans hb'

private theorem pairedSpinAverage_abs_leV4 {n : ℕ} (μ : Measure (Configuration n))
    [IsProbabilityMeasure μ] (F : Configuration n → Configuration n → ℝ) {M : ℝ}
    (h : ∀ σ τ, |F σ τ| ≤ M) :
    |∑ σ, ∑ τ, μ.real {σ} * μ.real {τ} * F σ τ| ≤ M := by
  have hsum : (∑ σ, μ.real {σ}) = 1 := by rw [sum_measureReal_singleton]; simp
  have hn (σ : Configuration n) : 0 ≤ μ.real {σ} := ENNReal.toReal_nonneg
  calc
    _ ≤ ∑ σ, ∑ τ, μ.real {σ} * μ.real {τ} * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hn σ) (hn τ))]
      exact mul_le_mul_of_nonneg_left (h σ τ) (mul_nonneg (hn σ) (hn τ))
    _ = ∑ σ, μ.real {σ} * M := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem clipMean_abs_leV4 (D : Trial) (q : Level) : |clipMean D q| ≤ 1 := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold clipMean
  apply realIntegral_abs_le_of_prob
  intro z
  let μ := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
  exact pairedSpinAverage_abs_leV4 μ _ (fun _ _ => clip_abs_le_oneV4 D _)

private theorem centeredPairClip_abs_leV4 (D : Trial) (q : Level) (σ τ : Configuration D.N) :
    |centeredPairClip D q σ τ| ≤ 2 := by
  have hClip := clip_abs_le_oneV4 D (overlap D.N σ τ - expectedSelfOverlap D q)
  have hMean := clipMean_abs_leV4 D q
  exact (abs_sub _ _).trans (by linarith)

private theorem enteringClip_abs_leV4 (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : |enteringClip D q g x| ≤ 2 := by
  unfold enteringClip
  exact pairedSpinAverage_abs_leV4 _ _ (centeredPairClip_abs_leV4 D q)

private theorem physicalProtectedPart_abs_leV4 {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (y : ObservedTreeSample D.N X.arity 3) (P : ProtectedPart) :
    |physicalProtectedPart q X y P| ≤ 4 := by
  have hWhole : |protectedValue q X y.2.1| ≤ 2 := centeredPairClip_abs_leV4 D q _ _
  have hEntering := enteringClip_abs_leV4 D q y.1 (y.2.2 0)
  cases P
  · exact hWhole.trans (by norm_num)
  · exact hEntering.trans (by norm_num)
  · exact (abs_sub _ _).trans (by linarith)

private theorem physicalComponentMoment_abs_leV4 (D : Trial) (hrow : RowKernelStatement)
    {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H) (a b : OverlapPart) (P : ProtectedPart) :
    |physicalComponentMoment (D := D) q X a b P| ≤ 16 := by
  let G := X.history.original
  have hraw := (hrow D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
  have rawProb : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    hraw G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 2 3) :=
    Marked.observedTreeLaw_probability (physicalRow D) G _ _ rawProb
  unfold physicalComponentMoment
  apply realIntegral_abs_le_of_prob
  intro y
  simp only [abs_mul]
  have h₀ := physicalProtectedPart_abs_leV4 q X y P
  have h₁ := physicalPairPart_abs_leV4 D G X.first y.1 y.2.1 (y.2.2 1) a
  have h₂ := physicalPairPart_abs_leV4 D G X.second y.1 y.2.1 (y.2.2 2) b
  exact (mul_le_mul (mul_le_mul h₀ h₁ (abs_nonneg _) (by norm_num)) h₂
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem list_map_sum_abs_leV4 {α : Type} (L : List α) (F : α → ℝ) {M : ℝ}
    (h : ∀ x, |F x| ≤ M) : |(L.map F).sum| ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ M + (L.length : ℝ) * M := (abs_add_le _ _).trans (add_le_add (h x) ih)
      _ = _ := by ring

private theorem trialClock_for_reservedTestV4 (transport : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {i : ℕ} {E : ExtractionInput}
    {p : ℝ} {X : IndexedTest} (test : ReservedTrialTestV2On D K i E p X) :
    VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
  rcases test.2.2.2 with hard | middle
  · exact transport D K .hard hard.1
  · exact transport D K .middle middle.1

set_option maxHeartbeats 600000 in

theorem componentClassValue_abs_leV4 (hrow : RowKernelStatement) (transport : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {i : ℕ} {E : ExtractionInput}
    {precision : ℝ} {X : IndexedTest} (test : ReservedTrialTestV2On D K i E precision X)
    (p q : Level) (c : Fin 13) :
    |componentClassValue D p q c| ≤ |sourcePrefactor D true| * (73 * 157 * 1152) := by
  obtain ⟨clock, mass⟩ := trialClock_for_reservedTestV4 transport test
  unfold componentClassValue
  split_ifs with choice
  · let A := (Classical.choice choice).val
    let W : (u : A.FirstChoice) → A.SecondChoice u → ℝ := fun u v =>
      let Y := A.summand u v
      let O := Y.history.testedOrigin Y.first
      let Q := Y.history.testedOrigin Y.second
      scalarSourceCumulant D Y 0 1 *
        ([OverlapPart.prefix, .thermal].map (fun a =>
          ([OverlapPart.prefix, .thermal].map (fun b =>
            ([ProtectedPart.whole, .projected, .privateResidual].map (fun P =>
              if componentClass (decide (q < p)) O Q a b P = some c then
                physicalComponentMoment (D := D) q Y a b P else 0)).sum)).sum)).sum
    have hW (u : A.FirstChoice) (_hu : ReservedMoveLegalV4 D A.base u) (v : A.SecondChoice u)
        (_hv : ReservedMoveLegalV4 D (u.apply A.first).after v) : |W u v| ≤ 1152 := by
      let Y := A.summand u v
      let F := fun a b P =>
        if componentClass (decide (q < p)) (Y.history.testedOrigin Y.first)
          (Y.history.testedOrigin Y.second) a b P = some c then physicalComponentMoment (D := D) q Y a b P else 0
      have hF (a b : OverlapPart) (P : ProtectedPart) : |F a b P| ≤ 16 := by
        unfold F
        split_ifs
        · exact physicalComponentMoment_abs_leV4 D hrow q Y a b P
        · norm_num
      let middle := fun a b => ([ProtectedPart.whole, .projected, .privateResidual].map (F a b)).sum
      have hm (a b : OverlapPart) : |middle a b| ≤ 48 := by
        have bound := list_map_sum_abs_leV4 [.whole,.projected,.privateResidual] (F a b) (hF a b)
        norm_num [middle] at bound ⊢
        exact bound
      let outer := fun a => ([OverlapPart.prefix, .thermal].map (middle a)).sum
      have ho (a : OverlapPart) : |outer a| ≤ 96 := by
        have bound := list_map_sum_abs_leV4 [.prefix,.thermal] (middle a) (hm a)
        norm_num [outer] at bound ⊢
        exact bound
      have hsum : |([OverlapPart.prefix, .thermal].map outer).sum| ≤ 192 := by
        have bound := list_map_sum_abs_leV4 [.prefix,.thermal] outer ho
        norm_num at bound ⊢
        exact bound
      change |scalarSourceCumulant D Y 0 1 * ([OverlapPart.prefix, .thermal].map outer).sum| ≤ 1152
      rw [abs_mul]
      exact (mul_le_mul (scalarCumulant_abs_leV4 D hrow clock mass Y 0 1) hsum
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hInt : |A.integral W| ≤ 73 * 157 * 1152 :=
      reservedConnectedIntegral_abs_leV4 A false W (by norm_num) hW
    change |sourcePrefactor D true * A.integral W| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hInt (abs_nonneg _)
  · simpa only [abs_zero] using mul_nonneg (abs_nonneg (sourcePrefactor D true)) (by norm_num : (0:ℝ) ≤ 73*157*1152)

end SKUpper
