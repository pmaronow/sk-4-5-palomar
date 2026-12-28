module
public import EnergyThermalCutResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

omit [IsFiniteMeasure χ] in
theorem weightedLongitudinal_normCost (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : X → Level) {H : X → Path.Point D → ℝ} {C E J₀ : ℝ}
    (hH : Moving.Weight (Path.law D) χ H C E)
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J₀) :
    Moving.NormCost (Path.law D) χ H (fun z => Thermal.longitudinalResidual D (p z)) J₀ :=
  ⟨hH.bounded.mono fun z hz => ⟨hz.1,hz.2,Thermal.directionMemLp hN hρ (p z) (p z) ⊤⟩,hJ⟩

theorem weightedLongitudinal_coarse (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : X → Level) {H : X → Path.Point D → ℝ} {C E : ℝ}
    (hH : Moving.Weight (Path.law D) χ H C E) (hχ : χ.real univ ≤ 1) :
    Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) (4*(C+1+E)) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hMark : Delay.Mark (Path.law D) (fun _ => (1:ℝ)) 1 :=
    ⟨one_pos,aestronglyMeasurable_const,.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hW := (hH.toCost hχ).fixed hMark
  rw [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one,mul_one] at hW
  refine (hW.scale (by norm_num : 0 ≤ (4:ℝ))).mono ?_
  filter_upwards [hH.bounded] with z hz
  unfold weightedLongitudinal
  simp only [mul_one]
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.1.fun_mul (Power.boundedPow (Thermal.directionMemLp hN hρ (p z) (p z) ⊤) 2)).integrable le_top)
    ((hz.1.integrable le_top).const_mul 4) ?_
  filter_upwards [hz.2] with ω hω
  rw [mul_comm 4]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (Thermal.directionBound D (p z) (p z) ω) 2
  rw [sq_abs,show (2:ℝ)^2=4 by norm_num] at hb
  exact mul_le_mul_of_nonneg_left hb hω

omit [IsFiniteMeasure χ] in
theorem weightedLongitudinal_later_majorant (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : X → Level) {H F : X → Path.Point D → ℝ} {C E J₀ Y₀ : ℝ}
    (hH : Moving.Weight (Path.law D) χ H C E)
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J₀)
    (hY : Moving.NormCost (Path.law D) χ H F Y₀) :
    Moving.Majorant χ (fun z => |∫ ω, H z ω*Thermal.longitudinalResidual D (p z) ω*F z ω ∂Path.law D|)
      (Real.sqrt J₀*Real.sqrt Y₀) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  exact weightedRowProduct_majorant (weightedLongitudinal_normCost D hN hρ p hH hJ) hY

omit [IsFiniteMeasure χ] in
theorem weightedLongitudinal_later_projected_majorant (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p t : X → Level) {H F : X → Path.Point D → ℝ} {C E J₀ Y₀ : ℝ}
    (hH : Moving.Weight (Path.law D) χ H C E)
    (hHm : ∀ᵐ z ∂χ, StronglyMeasurable[Path.past D (t z)] (H z))
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J₀)
    (hY : Moving.NormCost (Path.law D) χ H F Y₀) :
    Moving.Majorant χ (fun z => |∫ ω, H z ω*
      (Path.law D)[Thermal.longitudinalResidual D (p z)|Path.past D (t z)] ω*F z ω ∂Path.law D|)
      (Real.sqrt J₀*Real.sqrt Y₀) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have h := (weightedLongitudinal_normCost D hN hρ p hH hJ).project (fun z => Path.past D (t z))
    (hHm.mono fun z hz => ⟨Path.pastLe hN hρ (t z),hz⟩)
  exact weightedRowProduct_majorant h hY

end
end SKSharp.Energy
