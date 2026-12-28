module
public import SKUpper.Definitions.Local.VI.ReservedPairedPhaseExhaustionV3
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.Marked.ComparisonJetPair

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

private theorem abs_clip_le_valueV4 {b x : ℝ} (hb : 0 ≤ b) : |clip b x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · have hmin : 0 ≤ min b x := le_min hb hx
    rw [clip, max_eq_right ((neg_nonpos.mpr hb).trans hmin), abs_of_nonneg hmin, abs_of_nonneg hx]
    exact min_le_right _ _
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hc : max (-b) x ≤ 0 := max_le (neg_nonpos.mpr hb) hx'
    rw [clip, min_eq_right (hx'.trans hb), abs_of_nonpos hc, abs_of_nonpos hx']
    exact neg_le_neg (le_max_right _ _)

private theorem reservedWholeSlot_abs_leV4 {D : Trial} {H : HistoryTree 4}
    (a : ℝ) (ha : 0 ≤ a) (q : Level) (X : ConnectedSummand H) (orig : Bool)
    (y : ObservedTreeSample D.N X.arity 3) : |reservedWholeSlot (D := D) a q X orig y| ≤ 4 := by
  let V := if orig then physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix
    else physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix
  let B := enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q
  have hV : |V| ≤ 2 := by
    cases orig <;> dsimp [V] <;> apply physicalPairPart_abs_leV4
  change |reservedClip D q a B V| ≤ 4
  unfold reservedClip
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have hT := clip_abs_le_oneV4 D B
  have hC := clipMean_abs_leV4 D q
  have hR := (abs_clip_le_valueV4 (show 0 ≤ 2*|B|+a by positivity) (x := V)).trans hV
  have h₁ := mul_le_mul hT hR (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hC hV (abs_nonneg _) zero_le_one
  linarith

theorem reservedReplacementPair_product_abs_leV4 (hrow : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ) (ha : 0 ≤ a)
    (X : ConnectedSummand H) (orig : Bool) (fresh : OverlapPart) (rawError : Bool)
    (y : ObservedTreeSample D.N X.arity 3) :
    |(reservedReplacementPair (D := D) q a X orig fresh rawError y).1 *
        (reservedReplacementPair (D := D) q a X orig fresh rawError y).2| ≤ 16 := by
  let G := X.history.original
  let U := reservedWholeSlot (D := D) a q X orig
  let m := ∫ y, U y ∂physicalSummandLaw D X 2 3
  let O := if orig then X.first else X.second
  let F := if orig then X.second else X.first
  let wO : Fin 3 := if orig then 1 else 2
  let wF : Fin 3 := if orig then 2 else 1
  have hraw := (hrow D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
  have rawProb : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    hraw G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 2 3) :=
    Marked.observedTreeLaw_probability (physicalRow D) G _ _ rawProb
  have hU (z : ObservedTreeSample D.N X.arity 3) : |U z| ≤ 4 :=
    reservedWholeSlot_abs_leV4 a ha q X orig z
  have hm : |m| ≤ 4 := realIntegral_abs_le_of_prob hU
  have hP : |physicalProtectedPart q X y .whole| ≤ 2 := centeredPairClip_abs_leV4 D q _ _
  have hO := physicalPairPart_abs_leV4 D G O y.1 y.2.1 (y.2.2 wO) .prefix
  have hF := physicalPairPart_abs_leV4 D G F y.1 y.2.1 (y.2.2 wF) fresh
  have hFirst : |(reservedReplacementPair (D := D) q a X orig fresh rawError y).1| ≤ 8 := by
    cases rawError
    · change |U y - m| ≤ 8
      exact (abs_sub _ _).trans (by linarith [hU y, hm])
    · change |physicalProtectedPart q X y .whole *
        physicalPairPart D G O y.1 y.2.1 (y.2.2 wO) .prefix - U y| ≤ 8
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have h := mul_le_mul hP hO (abs_nonneg _) (by norm_num)
      linarith [hU y]
  rw [abs_mul]
  exact (mul_le_mul hFirst hF (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

end SKUpper
