module
public import UActualQuadraticEndpoints
public import UQuadraticTape
import all SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route SKSharp.RawTape
open scoped Classical ENNReal

namespace SKSharp.ActualRestoration
noncomputable section

open private source_face_right from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2

theorem abs_unitIntervalIntegral_le (f : ℝ → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M) : |∫ t in (0:ℝ)..1, f t| ≤ M := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hAe : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hM t ⟨ht.1.le,ht.2⟩
  have hm : (volume.restrict (Ioc (0:ℝ) 1)).real univ = 1 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  simpa only [Real.norm_eq_abs,hm,mul_one] using norm_integral_le_of_norm_le_const hAe

def decoratedRest {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (hX : 0 < X.arity) (h₁ : X.first.1 ≠ X.first.2) (h₂ : X.second.1 ≠ X.second.2) :
    DecoratedTest D where
  raw := ⟨X.arity,X.history,appendRestMoment X false⟩
  arity_pos := hX
  coefficient := 1
  coefficient_nonneg := zero_le_one
  pairs := [X.first,X.second]
  distinct := by
    intro ab h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact h₁
    · exact h₂
  bound := by
    intro σ
    simp [pairDefect,appendRestMoment,restoredDefect,abs_mul,pairMeet]

theorem actualRawRestDifference_integral {D : Trial} (jets : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (geo : RealizedSourceChoices D A) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (hX : 0 < X.arity) (h₁ : X.first.1 ≠ X.first.2)
    (h₂ : X.second.1 ≠ X.second.2) :
    let Z := decoratedRest (D := D) X hX h₁ h₂
    originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
      originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false) =
      ∫ t in (0:ℝ)..1, sourceJet A (sourceFace 0 t) [1] [Z.raw] := by
  let Z := decoratedRest (D := D) X hX h₁ h₂
  have hp : ∀ F ∈ [Z.raw], 0 < F.arity := by
    intro F hF
    rcases List.mem_singleton.mp hF with rfl
    exact hX
  have h := jets A geo [Z.raw] hp [] (sourceFace 0 0) 1 (by decide)
  have hInt := h.2.1 0 1 (by norm_num)
  have hZero : ((0:Level):ℝ) = 0 := rfl
  have hOne : ((1:Level):ℝ) = 1 := rfl
  simpa only [hZero,hOne,source_face_right,List.nil_append,sourceJet.eq_1,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    RawTreeTest.value,Z,decoratedRest] using hInt

end
end SKSharp.ActualRestoration
