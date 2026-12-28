module
public import SKUpper.Statements.II.VarianceMapTransportParts
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.I.HardTrialGeometry
public import SKUpper.Statements.I.MiddleTrialConstruction

@[expose] public section
noncomputable section
open MeasureTheory QuantitativeFollowup

namespace SKUpper

theorem varianceMapTransportTrialInputs_of_deps :
    OrdinaryContactStatement → PenalizedSlopeStatement → HardTrialFreeLawDensityStatement →
    MiddleTrialCoreStatement → SpinMomentsBracketsMeanEvolutionStatement →
    VarianceMapTransportTrialInputsStatement := by
  intro hcontact hslope hhard hmiddle hevolution
  have fixedSupport (D : Trial) (f : ℝ → ℝ) (hN : 2 ≤ D.N) (ht : D.ρ ≤ 1/2)
      (hf : Penalized D f) : VarianceClockSupport D := by
    obtain ⟨hzero, hlip⟩ := hslope.1 D f hf
    obtain ⟨_, hterminal, _, hnotOne⟩ := hslope.2.1 D f hf
    have hmono := (hevolution D hN hf.1).2.1
    refine ⟨⟨hf.1, hnotOne⟩, hN, ht, hzero, ?_, ?_⟩
    · intro q hq
      have hq01 := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q
      have hq0 := (abs_le.mp (hlip q hq 0)).1
      have hr : |((0 : Level) : ℝ) - (q : ℝ)| = (q : ℝ) := by
        change |0 - (q : ℝ)| = (q : ℝ)
        rw [zero_sub, abs_neg, abs_of_nonneg q.property.1]
      rw [hzero, hr] at hq0
      exact ⟨hq01.1, hq01.2, by linarith, by nlinarith [hterminal q hq, q.property.2]⟩
    · intro p hp q hq hpq
      have hr : (p : ℝ) ≤ (q : ℝ) := hpq
      exact ⟨sub_nonneg.mpr (hmono hpq),
        (abs_le.mp (hlip p hp q)).2.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hr)])⟩
  intro D K tag hD
  obtain ⟨hβ, hN, htag⟩ := hD
  cases tag with
  | ordinary =>
    obtain ⟨ho, ht, _, _⟩ := htag
    obtain ⟨hmean, hnotOne⟩ := hcontact D hN hβ ht ho
    exact ⟨⟨ht, hnotOne⟩, hmean⟩
  | hard =>
    obtain ⟨hstanding, hwin, μ, hfloor, hcomp, hpen⟩ := htag
    have ht := hwin.2.trans (hstanding.2.2.2.2.1.le.trans hstanding.2.2.2.2.2.1)
    have hdensity := hhard D K μ hβ ⟨hstanding, hfloor, hwin⟩ ⟨hfloor, hcomp, hpen⟩
    exact ⟨fixedSupport D _ hN ht hpen, hdensity.2.1⟩
  | middle =>
    obtain ⟨hstanding, hwin, hfloor, μ, hcomp, hpen⟩ := htag
    have ht := hwin.2.trans hstanding.2.2.2.2.2.1
    have hdensity := (hmiddle.2.2 D K μ hβ ⟨hstanding, hfloor, hwin⟩ hcomp hpen).2.1
    exact ⟨fixedSupport D _ hN ht hpen, hdensity.2.1⟩

end SKUpper
