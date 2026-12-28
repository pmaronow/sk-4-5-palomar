module
public import SKUpper.Route.Marked.TiedFirstRankReadout
public import SKUpper.Route.Marked.TiedFirstRankMeasure
public import SKUpper.Route.Marked.TaggedTiedFourJetBounds
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route.TiedFirstRank

open TaggedLaterV3
open private rankTailMass from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false

def averageRankJet (D : Trial) (p : Level) (x : ℝ) (i : Fin 4) : ℝ × ℝ :=
  ((∫ w, (rankJet D p x i w).1 ∂tailRanks D p),
    (∫ w, (rankJet D p x i w).2 ∂tailRanks D p))

theorem rankJet_integrable (D : Trial) (g : VarianceClockGeometry D) (p : Level) (x : ℝ) (i : Fin 4) :
    Integrable (fun w => (rankJet D p x i w).1) (tailRanks D p) ∧
      Integrable (fun w => (rankJet D p x i w).2) (tailRanks D p) := by
  by_cases h : i = 0 ∨ i = 1
  · let a := varianceMap D p
    let b (w : ℝ) := varianceMap D (freeQuantile D w)
    have hd : 0 < scalarSpeed D := g.2.2.1
    have hq : Measurable b := g.2.2.2.2.1.monotone.measurable.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    have hB : Measurable (fun w => childJetAt (tiedFourPairContinuation D a (b w)) x) :=
      (tiedFourPairJet_measurable D hd a).comp (hq.prodMk measurable_const)
    simp only [rankJet,h,ite_true]
    exact ⟨(integrable_const (1 : ℝ)).mono' hB.fst.aestronglyMeasurable
      (.of_forall fun w => (tiedFourPairJet_bound D hd a (b w) x).1),
      (integrable_const (2 * Real.exp (Real.sqrt (scalarSpeed D) ^ 2))).mono'
        hB.snd.aestronglyMeasurable (.of_forall fun w => (tiedFourPairJet_bound D hd a (b w) x).2)⟩
  · simp only [rankJet,h,ite_false]
    exact ⟨integrable_const _,integrable_const _⟩

theorem centered_rankJet
    (flow : PhysicalColumnScalarFlowProductStatement) {D : Trial}
    (hN : 2 ≤ D.N) (g : VarianceClockGeometry D) (p : Level) (x : ℝ) (i : Fin 4) :
    subJet (oldJet (rawJet D p x) i) (averageRankJet D p x i) =
      selectedChildJet (childJetAt (testedChildOnRanks D p) x)
        (childJetAt (unusedChildOnRanks D p) x) i := by
  by_cases h : i = 0 ∨ i = 1
  · simp only [oldJet,averageRankJet,rankJet,selectedChildJet,h,ite_true,subJet]
    apply Prod.ext
    · rfl
    · change 0 - (∫ w, deriv (tiedFourPairContinuation D (varianceMap D p)
          (varianceMap D (freeQuantile D w))) x ∂tailRanks D p) =
        deriv (testedChildOnRanks D p) x
      rw [zero_sub]
      exact (tiedFour_testedChildOnRanks_hasDerivAt g p x).deriv.symm
  · let a := varianceMap D p
    have hfun : unusedChildOnRanks D p = fun y => cdf D p * scalarColumnGradient D a y :=
      funext (unusedChildRankContribution flow hN g p)
    have hm : (tailRanks D p).real univ = 1 - cdf D p := by
      rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,rankTailMass D p]
    simp only [oldJet,averageRankJet,rankJet,selectedChildJet,h,ite_false,subJet,integral_const,
      smul_eq_mul,hm,hfun,childJetAt,deriv_const_mul_field]
    apply Prod.ext <;> dsimp only <;> ring

theorem oneTag_integrable {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ) (i : Fin 4) :
    Integrable (fun w => oneTagRow (rawJet D p x) i (rankJet D p x i w)) (tailRanks D p) :=
  integrable_coefficient_update (rankJet_integrable D g p x i).1 (rankJet_integrable D g p x i).2
    (originalChildJet (rawJet D p x)) i [rawJet D p x]

theorem integral_oneTag {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ) (i : Fin 4) :
    (∫ w, oneTagRow (rawJet D p x) i (rankJet D p x i w) ∂tailRanks D p) =
      oneTagRow (rawJet D p x) i (averageRankJet D p x i) :=
  integral_coefficient_update (rankJet_integrable D g p x i).1 (rankJet_integrable D g p x i).2
    (originalChildJet (rawJet D p x)) i [rawJet D p x]

theorem pairRow_left_integrable {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ)
    (i j : Fin 4) (v : ℝ × ℝ) :
    Integrable (fun w => pairRow (rawJet D p x) i j (rankJet D p x i w) v) (tailRanks D p) := by
  have h := integrable_coefficient_update (rankJet_integrable D g p x i).1
    (rankJet_integrable D g p x i).2 (replaceArm (originalChildJet (rawJet D p x)) j v) i []
  simp only [List.append_nil] at h
  exact h

theorem integral_pairRow_left {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ)
    (i j : Fin 4) (v : ℝ × ℝ) :
    (∫ w, pairRow (rawJet D p x) i j (rankJet D p x i w) v ∂tailRanks D p) =
      pairRow (rawJet D p x) i j (averageRankJet D p x i) v := by
  have h := integral_coefficient_update (rankJet_integrable D g p x i).1
    (rankJet_integrable D g p x i).2 (replaceArm (originalChildJet (rawJet D p x)) j v) i []
  simp only [List.append_nil] at h
  exact h

theorem pairRow_right_integrable {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ)
    {i j : Fin 4} (h : i ≠ j) (v : ℝ × ℝ) :
    Integrable (fun w => pairRow (rawJet D p x) i j v (rankJet D p x j w)) (tailRanks D p) := by
  simp_rw [pairRow_swap (rawJet D p x) h]
  exact pairRow_left_integrable g p x j i v

theorem integral_pairRow_right {D : Trial} (g : VarianceClockGeometry D) (p : Level) (x : ℝ)
    {i j : Fin 4} (h : i ≠ j) (v : ℝ × ℝ) :
    (∫ w, pairRow (rawJet D p x) i j v (rankJet D p x j w) ∂tailRanks D p) =
      pairRow (rawJet D p x) i j v (averageRankJet D p x j) := by
  simp_rw [pairRow_swap (rawJet D p x) h]
  exact integral_pairRow_left g p x j i v

end SKUpper.Route.TiedFirstRank
