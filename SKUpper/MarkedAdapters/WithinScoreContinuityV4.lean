module
public import SKUpper.MarkedAdapters.RootFinitePairDerivativeV4
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import all SKUpper.Marked.GenealogySourceSectionAssembly

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SKUpper.Marked

private theorem continuousOn_bounded_rank_integral {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℝ → Ω → ℝ) (B : ℝ)
    (hf : ∀ t, Integrable (f t) μ) (hb : ∀ t z, |f t z| ≤ B)
    (hc : ∀ z, ContinuousOn (fun t => f t z) (Icc 0 1)) :
    ContinuousOn (fun t => ∫ z, f t z ∂μ) (Icc 0 1) := by
  intro x hx
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun t => (hf t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb t z
  · exact integrable_const _
  · exact ae_of_all _ fun z => hc z x hx

set_option backward.isDefEq.respectTransparency false in

theorem withinPhysicalSlope_continuousOnV4
    (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ContinuousOn (fun t => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color t)) (Icc 0 1) := by
  classical
  let A := choices k H
  let ξ := sourceAxis ζ color
  let F := fun t => rankedSourceTests D A (ξ t) color P
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ := finite_addressRankMeasure D H.skeleton
  let _ := freeRanks_finite D
  let B := ∑ σ, |P σ|
  have hbB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP (σ) : |P σ| ≤ B := Finset.single_le_sum (fun i _ => abs_nonneg (P i)) (Finset.mem_univ σ)
  have integr (t : ℝ) := (realized k H hk).2 (ξ t) color P
  have bd (t : ℝ) := sourceRanked_bound (ξ t) color A P
    (rawNormalizationV4 D K tag domain.2.1 domain.2.2 (ξ t)).2 B hbB hP
  let X : RawTreeTest D := ⟨k,H,P⟩
  have graft (G : AddressedAppend H) :
      ContinuousOn (fun t => graftValue D (ξ t) color (addressedGraft G) P) (Icc 0 1) := by
    let Q := X.insert G (sourcePairTest D color (sourceDefect D))
    have h := sourceSpinMoment_continuousOnV4 reg bound D K tag domain G.after
      (Nat.zero_lt_of_lt G.first.isLt) ζ color Q.test
    exact h.congr fun t _ => (inserted_value X G (ξ t) color).symm
  have old (i j : Fin k) : ContinuousOn (fun t => if i = j then 0 else (F t).oldPair i j) (Icc 0 1) := by
    by_cases he : i = j
    · simpa only [he,ite_true] using (continuousOn_const (c := (0 : ℝ)) (s := Icc (0:ℝ) 1))
    · simpa only [ite_eq_right he,F,rankedSourceTests,dite_eq_left he] using graft (A.oldPair i j he)
  have olds : ContinuousOn (fun t => ∑ i : Fin k, ∑ j : Fin k,
      if i = j then 0 else (F t).oldPair i j) (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => old i j
  have fresh (i : Fin k) := continuousOn_bounded_rank_integral ω (fun t => (F t).oldFresh i) (B*2)
    (fun t => (integr t).1 i) (fun t b => (bd t).1 i b) (fun b => graft (A.oldFresh i b))
  have freshSum := continuousOn_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => fresh i)
  have sep := continuousOn_bounded_rank_integral (ω.prod ω) (fun t => Function.uncurry (F t).separate) (B*2)
    (fun t => (integr t).2.1) (fun t z => (bd t).2.1 z.1 z.2) (fun z => graft (A.separate z.1 z.2))
  let same := fun t b => cdf D (choiceAddress D H.skeleton b).2 * (F t).same b
  have sameC := continuousOn_bounded_rank_integral ω same (B*2) (fun t => (integr t).2.2.1)
    (fun t b => by
      have hn : 0 ≤ cdf D (choiceAddress D H.skeleton b).2 := Paper.parisiCDF_nonneg _ _
      have hu : cdf D (choiceAddress D H.skeleton b).2 ≤ 1 := Paper.parisiCDF_le_one _ _
      rw [show |same t b| = _ from abs_mul _ _,abs_of_nonneg hn]
      exact (mul_le_mul hu ((bd t).2.2.1 b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun b => continuousOn_const.mul (graft (A.same b)))
  let keep (z : AddressChoice H.vertices × ℝ) := (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2
  let branch := fun t (z : AddressChoice H.vertices × ℝ) => if keep z then (F t).branch z.1 z.2 else 0
  have br := continuousOn_bounded_rank_integral (ω.prod ν) branch (B*2) (fun t => (integr t).2.2.2.1)
    (fun t z => by
      by_cases h : keep z
      · simpa only [branch,ite_eq_left h] using (bd t).2.2.2.1 z.1 z.2
      · simp only [branch,ite_eq_right h,abs_zero]; positivity)
    (fun z => by
      by_cases h : keep z
      · simpa only [branch,ite_eq_left h,F,rankedSourceTests] using graft (A.branch z.1 z.2)
      · simpa only [branch,ite_eq_right h] using (continuousOn_const (c := (0:ℝ)) (s := Icc (0:ℝ) 1)))
  have brEq (t : ℝ) : (∫ z, branch t z ∂(ω.prod ν)) =
      ∫ b, (∫ w in {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w}, (F t).branch b w ∂ν) ∂ω := by
    rw [integral_prod _ (integr t).2.2.2.1]
    congr 1
    funext b
    have hm : MeasurableSet {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    exact integral_indicator hm
  have core := (((olds.sub ((continuousOn_const (c := (2 : ℝ))).mul freshSum)).add sep).add sameC).add br
  apply (sourceRoot_continuousOnV4 reg bound D K tag domain H hk ζ color).mul
  apply continuousOn_const.mul
  apply core.congr
  intro t ht
  simp only [rankedSourceEvaluation,integral_zero,mul_zero,add_zero]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  have sepEq : (∫ z, Function.uncurry (F t).separate z ∂(ω.prod ω)) =
      ∫ a, ∫ b, (F t).separate a b ∂ω ∂ω := integral_prod _ (integr t).2.1
  rw [sepEq,brEq]

def NumeratorRetainedFivePointwiseV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
  ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j x) atTop
    (𝓝 (withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x)))

theorem numeratorRetainedFiveScores_of_pointwiseV4 (reg : FiniteProfileRegularityV3)
    (bound : FiniteProfileScoreBoundV3) (scores : NumeratorRetainedFivePointwiseV4) : NumeratorRetainedFiveScoresV3 :=
  fun D K tag domain choices realized k H hk ζ color P => ⟨scores D K tag domain choices realized k H hk ζ color P,
    withinPhysicalSlope_continuousOnV4 reg bound D K tag domain choices realized H hk ζ color P⟩

end SKUpper.Marked
