module
public import EnergyThermalUpperScale
public import UWindowTrial
public import EnergyThermalUpperHistoryData
public import EnergyThermalMarkLift

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.UpperFlank SKSharp.BudgetScale SKSharp.LowerTruncation
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false

theorem actualUpperUnaryThermal {X : Type*} [MeasurableSpace X] {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let M := clockMass D.N D.β D.ρ
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v →
      ∀ {χ : Measure X} {p : X → Level} {U : ℝ},
        Measurable p → 0 ≤ U → χ.map p ≤ ENNReal.ofReal U • freeMeasure D →
        (∀ᵐ z ∂χ, v ≤ cdf D (p z)) →
        Majorant χ (fun z => SKUpper.longitudinal D (p z)) (U*K*A^4/M) ∧
        Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) (U*K*A^4/M) := by
  obtain ⟨W,κ,C,d,Q₀,S,T,hW,hκ,hC,hd,hQ₀,hS,hT,hD⟩ := actualUpperWeightedData hβ
  obtain ⟨W_c,C_c,hW_c,hC_c,hRoot⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨top,C₁,W₁,Q,_,_,hW₁,hQ,hControl⟩ := trial_controls hβ
  let K_c := max 1 (3*C_c)
  let Wstar := max W W_c
  let K := Q₀*K_c^2
  have hK_c : 1 ≤ K_c := le_max_left _ _
  have hK_c' := zero_lt_one.trans_le hK_c
  have hWstar : 0 ≤ Wstar := hW.le.trans (le_max_left _ _)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [hD,hControl,short_weighted_scales hK_c hQ hWstar B,eventually_ge_atTop (2:ℕ)]
    with n hnD hnControl hnScale hn
  intro ρ hρ hHalf O hO hOrd μ hPen D A M hAmax v hv χ p U hp hU hDom hCDF
  let r := radius n
  let η := Q*(root n)^40
  let u := 1/(K_c*A^2)
  have hr := radius_pos (by omega : 0 < n)
  have ht := hPen.1
  have hN : 2 ≤ D.N := hO.1.symm ▸ hn
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ 1 := (div_le_one (mul_pos hK_c' (pow_pos hA₀ _))).mpr
    (one_le_mul_of_one_le_of_one_le hK_c (one_le_pow₀ hA))
  have huV : 3*C_c*u ≤ v := by
    calc
      _ ≤ K_c*u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
      _ = (A^2)⁻¹ := by unfold u; field_simp [hK_c'.ne',hA₀.ne']
      _ ≤ _ := short_rank_floor hA hv
  obtain ⟨huCut,_,hScaled,hηu,_,_,hAr,_,_⟩ := hnScale A hA hAmax
  have hρr : ρ ≤ r := by
    have he : ρ = (A*r)*r := by
      change ρ=(ρ/r^2*r)*r
      field_simp [hr.ne']
      rw [mul_div_cancel_right₀ _ hr.ne']
    rw [he]
    exact mul_le_of_le_one_left hr.le hAr
  have hρδ : ρ ≤ parameter n^32 := by
    rw [parameter_sqrt]
    exact hρr.trans ((Real.le_sqrt hr.le hr.le).mpr (pow_le_of_le_one hr.le
      (radius_le (by omega : 0 < n)) (by decide : 2 ≠ 0)))
  obtain ⟨F,hΔ⟩ := hnControl ρ hρ hHalf O hO hOrd μ hPen
  have hPW₀ : 0 ≤ pressureWidth D := nonneg_of_mul_nonneg_right F.width_nonneg (zero_lt_one.trans_le hW₁)
  have hPW : pressureWidth D ≤ η := (le_mul_of_one_le_left hPW₀ hW₁).trans hΔ
  have hW' : W*pressureWidth D ≤ u^2 :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hPW₀).trans
      (mul_le_mul_of_nonneg_left hPW hWstar)).trans hScaled
  obtain ⟨geom,_⟩ := hnD ρ hρ hHalf hρδ O hO hOrd μ hPen u huCut hu₁ hW'
  have hΔu : W_c*pressureWidth D ≤ u :=
    (((mul_le_mul_of_nonneg_right (le_max_right _ _) hPW₀).trans
      (mul_le_mul_of_nonneg_left hPW hWstar)).trans hScaled).trans
      (pow_le_of_le_one hu.le hu₁ (by decide : 2 ≠ 0))
  have hCDFenv (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : cdf D a ≤ C_c*(a+W_c*pressureWidth D) :=
    ((hRoot n hn ρ hρ hHalf O hO hOrd μ hPen).2.1 a ha).1
  have hpCut : ∀ᵐ z ∂χ, p z ∈ cutoffBand u := hCDF.mono fun z hz =>
    (show u ≤ 2*u by linarith only [hu.le]).trans
      (short_weighted_cutoff_position D (zero_lt_one.trans_le hC_c) hu huV hΔu hCDFenv (p z) hz)
  obtain ⟨hV,hJ⟩ := signedThermal_unary_mark_price D hN geom p hp hpCut hU hDom
  have he : U*((Q₀/u^2)/M) = U*K*A^4/M := by
    unfold K u
    rw [div_pow,one_pow,div_div_eq_mul_div]
    ring
  exact ⟨he ▸ hJ,he ▸ hV⟩

end
end SKSharp.Energy
