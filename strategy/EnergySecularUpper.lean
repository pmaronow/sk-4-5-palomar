module
public import EnergySecularShell
public import UFineCDF
public import UActualWidth

@[expose] public section

open Set Filter MeasureTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem actualEarlierWindow_mass {β : ℝ} (hβ : 1 < β) :
    ∃ top Cw K : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ Cw ∧ 0 < K ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let Δ := Cw*pressureWidth D
    ∀ p : Level, (p:ℝ)+2*Δ ≤ top → ∀ η : ℝ, 0 ≤ η →
    ∀ ν : Measure Level, ν ≤ freeMeasure D →
    ∀ h : ℝ, 0 < h → Δ ≤ h → ν.real (earlierShell p η h) ≤ K*h := by
  obtain ⟨top,W,C,hTop,hW,hC,hInt⟩ := trialCenterInteriorMass hβ
  obtain ⟨W',C',hW',hC',hRoot⟩ := trialCenterCDFEnvelope hβ
  refine ⟨top,max W W',3*max C C',hTop,hW.trans (le_max_left _ _),by positivity,?_⟩
  intro n hn ρ hρ hρ₁ O ho hOrd μ hPen
  dsimp only
  let D := atProfile O μ
  let Δ := max W W'*pressureWidth D
  intro p hp η hη ν hν h hHp hΔ
  have hDef : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hBudget : 0 ≤ pressureBudget D.N := by unfold pressureBudget endpointWidth; positivity
  have hPW : 0 ≤ pressureWidth D := Real.rpow_nonneg (add_nonneg (div_nonneg hBudget D.timeRange.1) hDef) _
  have hDW : W*pressureWidth D ≤ Δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hPW
  have hDW' : W'*pressureWidth D ≤ Δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hPW
  have hΔ₀ : 0 ≤ Δ := mul_nonneg (zero_le_one.trans (hW.trans (le_max_left _ _))) hPW
  have hF : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hFin : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D) hν
  have hFull : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure D.profile.val D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ D.profile.property]
    exact Measure.le_add_left le_rfl
  obtain ⟨_,hcdf,_,_⟩ := hRoot n hn ρ hρ hρ₁ O ho hOrd μ hPen
  have hP : ν.real (Iic p) ≤ max C C'*((p:ℝ)+Δ) := calc
    _ ≤ cdf D p := ENNReal.toReal_mono (measure_ne_top _ _) ((hν.trans hFull) _)
    _ ≤ C'*((p:ℝ)+W'*pressureWidth D) := (hcdf p p.property).1
    _ ≤ C'*((p:ℝ)+Δ) := mul_le_mul_of_nonneg_left (by linarith only [hDW']) (zero_le_one.trans hC')
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg p.property.1 hΔ₀)
  have hI (q : Level) (hq : q ≤ p) : ν.real (Ioc q p) ≤ max C C'*(((p:ℝ)-(q:ℝ))+Δ) := calc
    _ ≤ (freeMeasure D).real (Ioc q p) := ENNReal.toReal_mono (measure_ne_top _ _) (hν _)
    _ ≤ C*(((p:ℝ)-(q:ℝ))+W*pressureWidth D) :=
      hInt n hn ρ hρ hρ₁ O ho hOrd μ hPen q p hq (by linarith only [hDW,hp])
    _ ≤ C*(((p:ℝ)-(q:ℝ))+Δ) := mul_le_mul_of_nonneg_left (by linarith only [hDW]) (zero_le_one.trans hC)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (sub_nonneg.mpr (show (q:ℝ) ≤ (p:ℝ) from hq)) hΔ₀)
  exact earlierWindow_mass_of_intervals ν p hη hΔ hHp (zero_le_one.trans (hC.trans (le_max_left _ _))) hI hP

theorem actualEarlierShell_mass {β : ℝ} (hβ : 1 < β) :
    ∃ top Cw K : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ Cw ∧ 0 < K ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let Δ := Cw*pressureWidth D
    ∀ p : Level, (p:ℝ)+2*Δ ≤ top → ∀ η : ℝ, 0 < η → Δ ≤ η →
    ∀ ν : Measure Level, ν ≤ freeMeasure D →
    ∀ h : ℝ, η ≤ h → ν.real (earlierShell p η h) ≤ K*h := by
  obtain ⟨top,W,K,hTop,hW,hK,h⟩ := actualEarlierWindow_mass hβ
  refine ⟨top,W,K,hTop,hW,hK,?_⟩
  intro n hn ρ hρ hρ₁ O ho hOrd μ hPen
  dsimp only
  intro p hp η hη hΔ ν hν d hd
  exact h n hn ρ hρ hρ₁ O ho hOrd μ hPen p hp η hη.le ν hν d (hη.trans_le hd) (hΔ.trans hd)

end
end SKSharp.Energy
