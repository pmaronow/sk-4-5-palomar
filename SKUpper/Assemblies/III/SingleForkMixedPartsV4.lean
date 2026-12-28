module
public import SKUpper.Statements.III.SingleForkMixedPartsV4
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.Marked.ComparisonJetPair
import SKUpper.Marked.SourceBindingV2
import QuantitativeFollowup.CavityTransferredThermalBudget

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal BigOperators
namespace SKUpper

private theorem enteringSelf_bounds (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : enteringSelf D q g x ∈ Icc (0 : ℝ) 1 := by
  unfold enteringSelf
  refine ⟨by positivity, (div_le_one (by exact_mod_cast D.positiveSize : (0 : ℝ) < D.N)).2 ?_⟩
  calc
    _ ≤ ∑ _ : Fin D.N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h (j : ℕ) :
          |vectorDyadicTailGradient D.profile.val D.β (oldTime D) q j (g, 0)
            (WithLp.toLp 2 x) i| ≤ 1 := by
        rw [vectorDyadicTailGradient, vectorFiniteTailGradient_eq_magnetization]
        exact vectorMagnetization_component_bound _ _ _ _ _ _ _
      have ht := ((EuclideanSpace.proj i).continuous.tendsto _).comp
        (tendsto_vectorDyadicTailGradient D.profile.val D.β (oldTime D) (oldTimeBound D)
          q (g, 0) (WithLp.toLp 2 x))
      have hb : |vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0)
          (WithLp.toLp 2 x) i| ≤ 1 := le_of_tendsto ht.abs (Eventually.of_forall h)
      simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hb (n := 2)
    _ = _ := by simp

private abbrev SummandSample (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H) :=
  ObservedTreeSample D.N X.arity 3

private def firstPart (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H)
    (a : OverlapPart) (y : SummandSample D X) : ℝ :=
  physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) a

private def secondPart (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H)
    (b : OverlapPart) (y : SummandSample D X) : ℝ :=
  physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) b

attribute [local irreducible] vectorMeasureGradient
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 90000 in
private theorem measurable_enteringSelf (D : Trial) (q : Level) :
    Measurable (Function.uncurry (enteringSelf D q)) := by
  let S := Couplings D.N × (Fin D.N → ℝ)
  have h1 : Measurable (fun s : S => (s.1, (0 : ℝ))) :=
    (measurable_fst : Measurable (Prod.fst : S → Couplings D.N)).prodMk measurable_const
  have h2 : Measurable (fun s : S => WithLp.toLp 2 s.2) :=
    (WithLp.measurable_toLp 2 (Fin D.N → ℝ)).comp (measurable_snd : Measurable (Prod.snd : S → Fin D.N → ℝ))
  let G : S → Field D.N := fun s =>
    vectorMeasureGradient D.profile.val D.β (oldTime D) q (s.1, 0) (WithLp.toLp 2 s.2)
  have hG : Measurable G :=
    (measurable_vectorMeasureGradient (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)).comp
      ((measurable_const (a := q)).prodMk (h1.prodMk h2))
  have hcoeff (l : Fin D.N) : Measurable (fun s : S => (WithLp.ofLp (G s)) l) :=
    (measurable_pi_apply l).comp ((WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp hG)
  unfold Function.uncurry enteringSelf
  change Measurable (fun s : S => (∑ l : Fin D.N, ((WithLp.ofLp (G s)) l)^2) / (D.N : ℝ))
  exact (Finset.measurable_sum Finset.univ fun l _ => (hcoeff l).pow_const 2).div_const _

section

attribute [local irreducible] enteringSelf overlap expectedSelfOverlap

set_option backward.isDefEq.respectTransparency false in
private theorem measurable_physicalPairPart (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (i : Fin 3) (a : OverlapPart) :
    Measurable (fun y : ObservedTreeSample D.N k 3 =>
      physicalPairPart D G ab y.1 y.2.1 (y.2.2 i) a) := by
  let S := ObservedTreeSample D.N k 3
  let m := pairMeet G ab
  have hx : Measurable (fun y : S => y.2.2 i) := (measurable_pi_apply i).comp measurable_snd.snd
  let read : S → Couplings D.N × (Fin D.N → ℝ) := fun y => (y.1, y.2.2 i)
  have hread : Measurable read := measurable_fst.prodMk hx
  let spinCost : (Fin k → Configuration D.N) → ℝ := fun s => overlap D.N (s ab.1) (s ab.2)
  have hcost : Measurable spinCost := measurable_of_finite spinCost
  have henter := (measurable_enteringSelf D m).comp hread
  have hspin : Measurable (fun y : S => y.2.1) := measurable_snd.fst
  cases a <;> simp only [physicalPairPart]
  · exact henter.sub (measurable_const (a := expectedSelfOverlap D m))
  · exact (hcost.comp hspin).sub henter

end

private theorem abs_physicalPairPart_le (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (g : Couplings D.N) (s : Fin k → Configuration D.N)
    (x : Fin D.N → ℝ) (a : OverlapPart) :
    |physicalPairPart D G ab g s x a| ≤ 2 := by
  have hmean := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) (pairMeet G ab)
  change expectedSelfOverlap D (pairMeet G ab) ∈ Icc (0 : ℝ) 1 at hmean
  have hunit := enteringSelf_bounds D (pairMeet G ab) g x
  have henter : |enteringSelf D (pairMeet G ab) g x| ≤ 1 := by
    rw [abs_of_nonneg hunit.1]
    exact hunit.2
  cases a
  · change |enteringSelf D (pairMeet G ab) g x - expectedSelfOverlap D (pairMeet G ab)| ≤ 2
    exact (abs_sub _ _).trans (by linarith [henter, abs_of_nonneg hmean.1, hmean.2])
  · change |overlap D.N (s ab.1) (s ab.2) - enteringSelf D (pairMeet G ab) g x| ≤ 2
    exact (abs_sub _ _).trans (by linarith [henter, Marked.comparison_abs_overlap_le (s ab.1) (s ab.2)])

private theorem pairProduct_integrable (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H)
    [IsFiniteMeasure (physicalSummandLaw D X 0 1)] (a b : OverlapPart) :
    Integrable (fun y => firstPart D X a y * secondPart D X b y) (physicalSummandLaw D X 0 1) := by
  refine (integrable_const (4 : ℝ)).mono' ((measurable_physicalPairPart D _ X.first 1 a).mul
    (measurable_physicalPairPart D _ X.second 2 b)).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |firstPart D X a y| * |secondPart D X b y| ≤ 4
  have ha : |firstPart D X a y| ≤ 2 := abs_physicalPairPart_le D _ _ _ _ _ _
  have hb : |secondPart D X b y| ≤ 2 := abs_physicalPairPart_le D _ _ _ _ _ _
  calc
    _ ≤ 2 * 2 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private theorem pair_part_sum (D : Trial) {k : ℕ} (G : OriginalTree k) (ab : Fin k × Fin k)
    (g : Couplings D.N) (s : Fin k → Configuration D.N) (x : Fin D.N → ℝ) :
    physicalPairPart D G ab g s x .prefix + physicalPairPart D G ab g s x .thermal =
    physicalRawPair D G ab s := by
  simp only [physicalPairPart, physicalRawPair]
  ring

private theorem iteratedIntegral_sum_of_ae
    {α γ I : Type} [MeasurableSpace α] [MeasurableSpace γ] [Fintype I]
    {μ : Measure α} {ν : Measure γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → γ → ℝ} {g : I → α → γ → ℝ}
    (hg : ∀ i, Integrable (Function.uncurry (g i)) (μ.prod ν))
    (hf : ∀ᵐ z ∂(μ.prod ν), f z.1 z.2 = ∑ i, g i z.1 z.2) :
    (∫ a, ∫ b, f a b ∂ν ∂μ) = ∑ i, ∫ a, ∫ b, g i a b ∂ν ∂μ := by
  have hsum : Integrable (fun z : α × γ => ∑ i, g i z.1 z.2) (μ.prod ν) :=
    integrable_finsetSum _ fun i _ => hg i
  calc
    _ = ∫ a, ∫ b, ∑ i, g i a b ∂ν ∂μ := by
      apply integral_congr_ae
      exact (Measure.ae_ae_of_ae_prod hf).mono fun _ h => integral_congr_ae h
    _ = ∫ (z : α × γ), ∑ i, g i z.1 z.2 ∂(μ.prod ν) := (integral_prod _ hsum).symm
    _ = ∑ i, ∫ (z : α × γ), g i z.1 z.2 ∂(μ.prod ν) :=
      integral_finsetSum _ fun i _ => hg i
    _ = _ := Finset.sum_congr rfl fun i _ => integral_prod _ (hg i)

set_option maxHeartbeats 800000 in
private theorem withinMoveIntegral_sum_of_ae {D : Trial} {k : ℕ} (H : HistoryTree k)
    {I : Type} [Fintype I] {f : WithinMove H.vertices k → ℝ} {g : I → WithinMove H.vertices k → ℝ}
    (hg : ∀ c, RankedSourceIntegrable D H.skeleton (singleForkWithinTests (g c)))
    (hf : SingleForkWithinAE (D := D) H fun u => f u = ∑ c, g c u) :
    withinMoveIntegral (D := D) H f = ∑ c, withinMoveIntegral (D := D) H (g c) := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  obtain ⟨hOld, hFresh, hSeparate, hSame, hBranch⟩ := hf
  have hO (i j : Fin k) :
      (if i = j then 0 else (singleForkWithinTests f).oldPair i j) =
        ∑ c, if i = j then 0 else (singleForkWithinTests (g c)).oldPair i j := by
    by_cases hij : i = j
    · simp [hij]
    · simpa only [singleForkWithinTests, hij, ite_false, dite_eq_left hij] using hOld i j hij
  have old :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (singleForkWithinTests f).oldPair i j) =
        ∑ c, ∑ i : Fin k, ∑ j : Fin k,
          if i = j then 0 else (singleForkWithinTests (g c)).oldPair i j := by
    simp_rw [hO]
    simp_rw [show ∀ (i : Fin k), (∑ j : Fin k, ∑ c, if i = j then 0 else
        (singleForkWithinTests (g c)).oldPair i j) = ∑ c, ∑ j : Fin k, if i = j then 0 else
          (singleForkWithinTests (g c)).oldPair i j from fun i => Finset.sum_comm]
    exact Finset.sum_comm
  have hfresh (i : Fin k) :
      (∫ a, f (.oldFresh i a) ∂ω) = ∑ c, ∫ a, g c (.oldFresh i a) ∂ω :=
    (integral_congr_ae (hFresh i)).trans (integral_finsetSum _ fun c _ => (hg c).1 i)
  have fresh :
      (∑ i : Fin k, ∫ a, f (.oldFresh i a) ∂ω) =
        ∑ c, ∑ i : Fin k, ∫ a, g c (.oldFresh i a) ∂ω := by
    simp_rw [hfresh]
    exact Finset.sum_comm
  have separate := iteratedIntegral_sum_of_ae (μ := ω) (ν := ω)
    (f := fun a b => f (.separate a b)) (g := fun c a b => g c (.separate a b))
    (fun c => (hg c).2.1) hSeparate
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω) =
        ∑ c, ∫ a, cdf D (choiceAddress D H.skeleton a).2 * g c (.same a) ∂ω := by
    refine (integral_congr_ae ?_).trans (integral_finsetSum _ fun c _ => (hg c).2.2.1)
    filter_upwards [hSame] with a ha
    rw [ha, Finset.mul_sum]
  let U (a : AddressChoice H.vertices) := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hU (a : AddressChoice H.vertices) : MeasurableSet (U a) :=
    measurableSet_lt measurable_const (parisiFreeQuantile_measurable _ _)
  have branch :
      (∫ a, ∫ w in U a, f (.branch a w) ∂ν ∂ω) =
        ∑ c, ∫ a, ∫ w in U a, g c (.branch a w) ∂ν ∂ω := by
    simp_rw [← integral_indicator (hU _)]
    apply iteratedIntegral_sum_of_ae
    · intro c
      change Integrable (fun z : AddressChoice H.vertices × ℝ =>
        (U z.1).indicator (fun w => g c (.branch z.1 w)) z.2) (ω.prod ν)
      exact (hg c).2.2.2.1
    · filter_upwards [hBranch] with z hz
      by_cases hmem : z.2 ∈ U z.1
      · simpa only [Set.indicator_of_mem hmem] using hz hmem
      · simp only [Set.indicator_of_notMem hmem, Finset.sum_const_zero]
  change rankedSourceEvaluation D H.skeleton (singleForkWithinTests f) =
    ∑ c, rankedSourceEvaluation D H.skeleton (singleForkWithinTests (g c))
  unfold rankedSourceEvaluation
  rw [old]
  dsimp only [singleForkWithinTests]
  rw [fresh, separate, same, branch]
  simp only [integral_zero, mul_zero, add_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, U, ω, ν]

private theorem connectedIntegral_sum_of_sections {D : Trial} (A : ConnectedAppends D 2)
    {I : Type} [Fintype I] {f : (u : A.FirstChoice) → A.SecondChoice u → ℝ}
    {g : I → (u : A.FirstChoice) → A.SecondChoice u → ℝ}
    (hg : ∀ c, singleForkRankedIntegrableV4 A (g c)) (hf : ∀ u v, f u v = ∑ c, g c u v) :
    A.integral f = ∑ c, A.integral (g c) := by
  unfold ConnectedAppends.integral
  refine withinMoveIntegral_sum_of_ae _ (fun c => (hg c).2) ?_
  have inner (u : A.FirstChoice) (hi : ∀ c, RankedSourceIntegrable D
      (u.apply A.first).after.skeleton (singleForkWithinTests (g c u))) :
      withinMoveIntegral (D := D) (u.apply A.first).after (f u) =
        ∑ c, withinMoveIntegral (D := D) (u.apply A.first).after (g c u) :=
    withinMoveIntegral_sum_of_ae _ hi ⟨fun i j h => hf u _, fun i => .of_forall fun a => hf u _,
      .of_forall fun _ => hf u _, .of_forall fun _ => hf u _, .of_forall fun _ _ => hf u _⟩
  refine ⟨fun i j h => inner _ (fun c => (hg c).1.1 i j h), ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ae_all_iff.mpr fun c => (hg c).1.2.1 i).mono fun a ha => inner _ ha
  · exact (ae_all_iff.mpr fun c => (hg c).1.2.2.1).mono fun _ h => inner _ h
  · exact (ae_all_iff.mpr fun c => (hg c).1.2.2.2.1).mono fun a ha => inner _ ha
  · exact (ae_all_iff.mpr fun c => (hg c).1.2.2.2.2).mono fun z hz hm =>
      inner _ fun c => hz c hm

private theorem partMoment_sum (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H) :
    physicalSourceMoment D X 0 1 (fun _ => 1) =
      singleForkPartMomentV4 D X .bothPrefixes +
        (singleForkPartMomentV4 D X .oneThermal + singleForkPartMomentV4 D X .bothThermal) := by
  let G := X.history.original
  have hraw := (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 0 1) :=
    Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  change (∫ y, 1 * physicalRawPair D X.history.original X.first y.2.1 *
      physicalRawPair D X.history.original X.second y.2.1 ∂physicalSummandLaw D X 0 1) = _
  have hab := (pairProduct_integrable D X .prefix .thermal).add (pairProduct_integrable D X .thermal .prefix)
  have h₁ := integral_add (pairProduct_integrable D X .prefix .prefix)
    (hab.add (pairProduct_integrable D X .thermal .thermal))
  have h₂ := integral_add hab (pairProduct_integrable D X .thermal .thermal)
  simp only [Pi.add_apply] at h₁ h₂
  change _ =
    (∫ y, firstPart D X .prefix y * secondPart D X .prefix y ∂physicalSummandLaw D X 0 1) +
    ((∫ y, firstPart D X .prefix y * secondPart D X .thermal y +
      firstPart D X .thermal y * secondPart D X .prefix y ∂physicalSummandLaw D X 0 1) +
      ∫ y, firstPart D X .thermal y * secondPart D X .thermal y ∂physicalSummandLaw D X 0 1)
  rw [← h₂, ← h₁]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [firstPart, secondPart, ← pair_part_sum D _ X.first y.1 y.2.1 (y.2.2 1),
      ← pair_part_sum D _ X.second y.1 y.2.1 (y.2.2 2)]
    ring

private theorem drawn_eq_false_of_tagged {H : HistoryTree 2} {q : Level} (X : ConnectedSummand H)
    (h : singleForkTaggedV4 q X) : singleForkDrawnV4 X = false := by
  unfold singleForkDrawnV4
  rcases h.1.2 with he | hl
  · simp [he, isDrawn]
  · simp [hl, isDrawn]

theorem SingleForkRealizedSourceV4.mixed_eq_add_parts {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (S : SingleForkRealizedSourceV4 D) (htag : tag ≠ .ordinary) (hD : SectionFive D K tag)
    (sections : SingleForkMixedRankedSectionsV4Statement) {q : Level} (hq : q ∈ physicalInterior) :
    S.mixed q = S.mixedPart .bothPrefixes q + S.mixedPart .oneThermal q +
      S.mixedPart .bothThermal q := by
  let A := S.appends q
  obtain ⟨hFresh, hOriginal, hParts⟩ := sections D K tag htag hD S q hq
  let f (u : A.FirstChoice) (v : A.SecondChoice u) := singleForkRawTestV4 (D := D) (A.summand u v)
  let tests (i : Fin 5) : (u : A.FirstChoice) → A.SecondChoice u → ℝ :=
    ![singleForkFreshRankedTestV4 A, singleForkOriginalRankedTestV4 A q,
      singleForkMixedPartTestV4 A q .bothPrefixes, singleForkMixedPartTestV4 A q .oneThermal,
      singleForkMixedPartTestV4 A q .bothThermal] i
  have htest (i : Fin 5) : singleForkRankedIntegrableV4 A (tests i) := by
    fin_cases i
    · exact hFresh
    · exact hOriginal
    · exact hParts .bothPrefixes
    · exact hParts .oneThermal
    · exact hParts .bothThermal
  have hsum := connectedIntegral_sum_of_sections A htest (f := f) (fun u v => by
    let X := A.summand u v
    change singleForkRawTestV4 (D := D) X = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, tests, Matrix.cons_val_zero,
      Matrix.cons_val_succ, singleForkFreshRankedTestV4, singleForkOriginalRankedTestV4,
      singleForkMixedPartTestV4, show A.summand u v = X from rfl]
    by_cases ho : singleForkTaggedV4 q X
    · simp [ho, drawn_eq_false_of_tagged X ho]
    by_cases hd : singleForkDrawnV4 X = true
    · simp [ho, hd]
    simp [ho, hd, singleForkRawTestV4, partMoment_sum]
    ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, tests, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at hsum
  unfold SingleForkRealizedSourceV4.mixed SingleForkRealizedSourceV4.full
    SingleForkRealizedSourceV4.bothFresh SingleForkRealizedSourceV4.bothOriginal
    SingleForkRealizedSourceV4.mixedPart
  dsimp only
  change sourcePrefactor D false * A.integral f - sourcePrefactor D false *
    A.integral (singleForkFreshRankedTestV4 A) - sourcePrefactor D false *
    A.integral (singleForkOriginalRankedTestV4 A q) = _
  rw [hsum]
  ring

end SKUpper
