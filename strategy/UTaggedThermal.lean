module
public import UActualOdd
public import SKUpper.Route.RetainedTwiceOriginalReducer
import all SKUpper.Route.RetainedTwiceOriginalReducer
import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal BigOperators Classical

namespace SKSharp
noncomputable section

open SKUpper.W.K_III_7_2_twice_original_thermal_V5_5f2b61ead733 (taggedPrefixTest taggedGapTest)
open private singleFork_summand_gap from SKUpper.Route.RetainedTwiceOriginalReducer
open private connectedIntegral_sum_of_sections from SKUpper.Assemblies.III.SingleForkMixedPartsV4

theorem twiceTaggedThermal_bound {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) (q : Level)
    {L : ℝ} (hL : 0 ≤ L) (hOdd : SingleForkOddBlocksOnShellV4 S q L)
    (sections : let A := S.appends q
      singleForkRankedIntegrableV4 A (taggedPrefixTest A q) ∧
      singleForkRankedIntegrableV4 A (taggedGapTest A q))
    (gap : let A := S.appends q
      ∀ u v, singleForkLegalMoveV4 D A.base u →
        singleForkLegalMoveV4 D (u.apply A.first).after v →
        let X := A.summand u v
        singleForkTaggedV4 q X →
        |physicalSourceMoment D X 0 1 (fun _ => 1) - singleForkPhysicalPrefixProduct D X| ≤
          physicalThermalSquare D q) :
    |S.bothOriginal q - S.taggedPrefix q| ≤
      (D.β^4/8) * (9198*L*(varianceMap D q : ℝ) + 11184*cdf D q) * physicalThermalSquare D q := by
  let A := S.appends q
  let P := taggedPrefixTest A q
  let R := taggedGapTest A q
  let G (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    let X := A.summand u v
    physicalSourceMoment D X 0 1 (fun _ => 1) - singleForkPhysicalPrefixProduct D X
  let test (i : Fin 2) : (u : A.FirstChoice) → A.SecondChoice u → ℝ := ![P,R] i
  have hi (i : Fin 2) : singleForkRankedIntegrableV4 A (test i) := by
    fin_cases i
    · exact sections.1
    · exact sections.2
  have hlin := connectedIntegral_sum_of_sections A hi
    (f := singleForkOriginalRankedTestV4 A q) (fun u v => by
      simp only [Fin.sum_univ_two,test,Matrix.cons_val_zero,Matrix.cons_val_one,R,taggedGapTest,P]
      ring)
  have hlinear : A.integral (singleForkOriginalRankedTestV4 A q) = A.integral P + A.integral R := by
    simpa only [Fin.sum_univ_two,test,Matrix.cons_val_zero,Matrix.cons_val_one] using hlin
  have hraw : S.bothOriginal q =
      sourcePrefactor D false * A.integral (singleForkOriginalRankedTestV4 A q) := rfl
  have hprefix : S.taggedPrefix q = sourcePrefactor D false * A.integral P := by
    unfold SingleForkRealizedSourceV4.taggedPrefix singleForkTaggedPrefixWith
    apply congrArg (sourcePrefactor D false * ·)
    apply congrArg A.integral
    funext u v
    dsimp only [P,taggedPrefixTest]
    by_cases h : singleForkTaggedV4 q (A.summand u v)
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  have hR : R = fun u v => let X := A.summand u v
      if singleForkTaggedV4 q X then scalarSourceCumulant D X 0 1 * G u v else 0 := by
    funext u v
    dsimp only [R,taggedGapTest,taggedPrefixTest,singleForkOriginalRankedTestV4,G]
    by_cases h : singleForkTaggedV4 q (A.summand u v)
    · simp only [ite_eq_left h,singleForkRawTestV4,mul_sub]
    · simp only [ite_eq_right h,sub_zero]
  rw [hraw,hprefix,← mul_sub,hlinear,add_sub_cancel_left,hR]
  exact twiceTaggedReadout_bound clock mass S q hL (integral_nonneg fun _ => sq_nonneg _) hOdd G gap

theorem nativeTaggedThermalFine {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
        D.β = β → tag ≠ .ordinary → ∀ (S : SingleForkRealizedSourceV4 D) (q : Level), q < 1 →
        (let A := S.appends q;
          singleForkRankedIntegrableV4 A (taggedPrefixTest A q) ∧
          singleForkRankedIntegrableV4 A (taggedGapTest A q)) →
        |S.bothOriginal q - S.taggedPrefix q| ≤
          B * ((varianceMap D q:ℝ) + cdf D q) * physicalThermalSquare D q := by
  obtain ⟨L,hL,hOdd⟩ := actualSingleForkOdd hβ
  let B := (β^4/8) * (9198*L + 11184)
  have hB : 0 < B := by
    dsimp [B]
    have hb : 0 < β := zero_lt_one.trans hβ
    positivity
  refine ⟨B,hB,?_⟩
  intro D K tag hD hDB hTag S q hq hSections
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  have hDom : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
  have hGap := singleFork_summand_gap hDom clock.1.1 (Marked.singleForkRealizedAppendsV4 q S.choices S.realized)
  have hh := twiceTaggedThermal_bound clock mass S q hL (hOdd D hDB hD.2.1 clock mass S q hq)
    hSections hGap
  refine hh.trans ?_
  rw [hDB]
  have hV : 0 ≤ (varianceMap D q:ℝ) := (varianceMap D q).property.1
  have hC : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  have hT : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  have hInner : 9198*L*(varianceMap D q:ℝ) + 11184*cdf D q ≤
      (9198*L+11184)*((varianceMap D q:ℝ)+cdf D q) := by
    nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9198) hL) hC,hV]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInner (by positivity)) hT).trans_eq
    (by dsimp [B]; ring)

end
end SKSharp
