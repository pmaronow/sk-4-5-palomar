module
public import UNativeNearCut
public import USummableAssembly
import all UVarianceAssembly
import all UFarSummation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp
noncomputable section

open private interior_ae_of_clock from UVarianceAssembly
open private cutLog_count farVariance_union_finset from UFarSummation

def nativeHighBandIndices (D : Trial) (A : ℝ) : Finset ℕ :=
  (cutBandIndices D.s).filter (fun i => rankCut A < bandValue D.s i)

def nativeHighNearRetained (D : Trial) (A far : ℝ) : Set Level :=
  ⋃ i ∈ nativeHighBandIndices D A, nativeNearRetained D i far

private theorem nativeNearCutSum {D : Trial} {A far C : ℝ} (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hC : 0 ≤ C)
    (hMasks : ∀ i ∈ nativeHighBandIndices D A,
      D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeNearDeleted D i far)) ≤ C) :
    D.ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A far)) ≤
      D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeHighNearRetained D A far)) +
        ((cutBandIndices D.s).card:ℝ)*C := by
  let H := highNearLevels D A far
  let T := nativeHighBandIndices D A
  let R := nativeHighNearRetained D A far
  let X := fun i => nativeNearDeleted D i far
  let μ := freeMeasure D
  have hInterior : MeasurableSet (physicalInterior : Set Level) := by
    change MeasurableSet ({q : Level | 0 < (q : ℝ)} ∩ {q : Level | (q : ℝ) < 1})
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hEq := Measure.restrict_eq_self_of_ae_mem
    (ae_mono (Measure.restrict_le_self (μ := μ) (s := H)) (interior_ae_of_clock clock mass))
  rw [Measure.restrict_restrict hInterior] at hEq
  have hSub : physicalInterior ∩ H ⊆ R ∪ ⋃ i ∈ T, X i := by
    intro p hp
    obtain ⟨i,hi,hpN,hpR⟩ := mem_iUnion₂.mp hp.2
    have hiT : i ∈ T := Finset.mem_filter.2 ⟨hi,hpR⟩
    by_cases hDel : p ∈ X i
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hiT,hDel⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,hiT,⟨hpN,hp.1⟩,hDel⟩)
  have hμ : μ.restrict H ≤ μ.restrict R + μ.restrict (⋃ i ∈ T, X i) := by
    rw [← hEq]
    exact (Measure.restrict_mono hSub le_rfl).trans (Measure.restrict_union_le _ _)
  have hInt := (physicalTraceDecompositionV3 D hρ).varianceIntegrable
  have hInt' : Integrable (varianceIntegrand D) (μ.restrict R + μ.restrict (⋃ i ∈ T, X i)) :=
    hInt.restrict.add_measure hInt.restrict
  have hPrice := integral_mono_measure hμ (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hInt'
  change integratedVariance D (μ.restrict H) ≤
    ∫ q, varianceIntegrand D q ∂(μ.restrict R + μ.restrict (⋃ i ∈ T, X i)) at hPrice
  rw [integral_add_measure hInt.restrict hInt.restrict] at hPrice
  have hSum := farVariance_union_finset D hρ T X
  have hFin : D.ρ*∑ i ∈ T, integratedVariance D (μ.restrict (X i)) ≤
      ((cutBandIndices D.s).card:ℝ)*C := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hMasks).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hC
  have h := mul_le_mul_of_nonneg_left (hPrice.trans (add_le_add_right hSum _)) hρ.le
  rw [mul_add] at h
  exact h.trans (add_le_add_right hFin _)

def NativeRetainedVariance (β : ℝ) (K : Constants β) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial) (_hN : D.N = n) (hβ : D.β = β),
      SectionFive D (hβ.symm ▸ K) .middle →
      let A := D.ρ/hardStart n
      D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeHighNearRetained D A K.far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+D.ρ*defect D/4

def NativeHighNearVarianceOn (β : ℝ) (K : Constants β) (eligible : Trial → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial) (_hN : D.N = n) (hβ : D.β = β),
      SectionFive D (hβ.symm ▸ K) .middle → eligible D →
      let A := D.ρ/hardStart n
      D.ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A K.far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+D.ρ*defect D/4

def NativeRetainedVarianceOn (β : ℝ) (K : Constants β) (eligible : Trial → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial) (_hN : D.N = n) (hβ : D.β = β),
      SectionFive D (hβ.symm ▸ K) .middle → eligible D →
      let A := D.ρ/hardStart n
      D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeHighNearRetained D A K.far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+D.ρ*defect D/4

theorem NativeHighNearVariance.on {β : ℝ} {K : Constants β} (h : NativeHighNearVariance β K)
    (eligible : Trial → Prop) : NativeHighNearVarianceOn β K eligible := by
  obtain ⟨C,hC,hPrice⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hPrice] with n hPrice
  exact fun D hN hβ hFive _ => hPrice D hN hβ hFive

theorem nativeMiddleNear_of_retainedOn {β : ℝ} (hβ : 1 < β) (K : Constants β)
    {eligible : Trial → Prop} (hRemain : NativeRetainedVarianceOn β K eligible) :
    NativeHighNearVarianceOn β K eligible := by
  obtain ⟨B,hB,getCut⟩ := nativeMiddleNearCut hβ
  let K₁ : Constants β := { K with
    defectFactor := max B K.defectFactor
    positive := ⟨K.positive.1,K.positive.2.1,K.positive.2.2.1,K.positive.2.2.2.1,
      K.positive.2.2.2.2.1,K.positive.2.2.2.2.2.1,K.positive.2.2.2.2.2.2.1,
      K.positive.2.2.2.2.2.2.2.1,hB.trans_le (le_max_left _ _),K.positive.2.2.2.2.2.2.2.2.2⟩
  }
  obtain ⟨C,hC,cut⟩ := getCut K₁ (le_max_left _ _)
  obtain ⟨C₁,hC₁,getRetained⟩ := hRemain
  let c := 2+(Real.log 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C₁+c*C,add_pos hC₁ (mul_pos hc hC),?_⟩
  filter_upwards [eventually_ge_atTop 1,cut,getRetained,nativeMiddleRelative_large K.positive.2.1,
    eventual_logSize_le_relative_rpow (show 0 < (1/4:ℝ) by norm_num)
      (show 0 < (1/10000:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)] with n hn hCut hRemain hLarge hLog
  intro D hN hDB hFive hEligible
  subst n
  let K' : Constants D.β := hDB.symm ▸ K
  let A := D.ρ/hardStart D.N
  let P := pressureBudget D.N
  have hSt : Standing K' D.N := hFive.2.2.1
  have hW := hFive.2.2.2.1
  have hs := hFive.2.2.2.2.1
  have hFive' : SectionFive D (hDB.symm ▸ K₁) .middle := by
    cases hDB
    exact hFive
  have hCut' : K'.cutoff = K.cutoff := by unfold K'; cases hDB; rfl
  have hAHeavy : (radius D.N)^(-(1/4:ℝ)) ≤ A := hLarge D.ρ (hCut' ▸ hW.1)
  have hHard := hSt.2.2.2.1.le.trans hW.1
  have hr := radius_pos D.positiveSize
  have hR := (sq_pos_of_pos hr).trans_le hHard
  have hP : 0 < P := pow_pos hr 4
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hHard
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨clock,mass⟩ := nativeFarInputs.transport D K' .middle hFive
  have hsN : (D.N:ℝ)⁻¹ ≤ D.s := by rw [hs]; exact hSt.2.2.2.2.2.2.2.2.2.2.2
  have hCount := (cutLog_count D hsN).1
  have hMask (i : ℕ) (hi : i ∈ nativeHighBandIndices D A) :
      D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeNearDeleted D i K.far)) ≤
        C*P*A^(-(1/1000:ℝ)) := (hCut D rfl hDB hFive' i (Finset.mem_filter.mp hi).2.le).2.2
  have hSum := nativeNearCutSum hR clock mass (by positivity : 0 ≤ C*P*A^(-(1/1000:ℝ))) hMask
  have hRet := hRemain D rfl hDB hFive hEligible
  have hL : logSize D.N ≤ A^(1/10000:ℝ) := by simpa only [Real.rpow_one] using hLog A hAHeavy
  have hLoss : ((cutBandIndices D.s).card:ℝ)*(C*P*A^(-(1/1000:ℝ))) ≤
      c*C*P*A^(-(1/10000:ℝ)) := by
    calc
      _ ≤ (c*A^(1/10000:ℝ))*(C*P*A^(-(1/1000:ℝ))) := by gcongr; exact hCount.trans (by gcongr)
      _ = c*C*P*A^(-(9/10000:ℝ)) := by
        have hAeq : A^(1/10000:ℝ)*A^(-(1/1000:ℝ)) = A^(-(9/10000:ℝ)) := by
          rw [← Real.rpow_add hA₀,show (1/10000:ℝ)+ -(1/1000) = -(9/10000) by norm_num]
        linear_combination c*C*P*hAeq
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  exact (hSum.trans (add_le_add hRet hLoss)).trans_eq (by ring)

theorem nativeMiddleNear_of_retained {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (hRemain : NativeRetainedVariance β K) : NativeHighNearVariance β K := by
  obtain ⟨C,hC,hPrice⟩ := hRemain
  have hOn : NativeRetainedVarianceOn β K (fun _ => True) := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hPrice] with n hPrice
    exact fun D hN hβ hFive _ => hPrice D hN hβ hFive
  obtain ⟨C',hC',hFinal⟩ := nativeMiddleNear_of_retainedOn hβ K hOn
  refine ⟨C',hC',?_⟩
  filter_upwards [hFinal] with n hFinal
  exact fun D hN hβ hFive => hFinal D hN hβ hFive trivial

end
end SKSharp
