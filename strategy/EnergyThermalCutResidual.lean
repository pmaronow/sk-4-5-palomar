module
public import EnergyThermalWeightedResidual
public import MovingResidual
public import MovingEndpoint
public import EnergyRankCost

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

def thermalCutSquare (D : Trial) (ν : Measure Level) (ω : Path.Point D) :=
  ∫ q, (Thermal.longitudinalResidual D q ω)^2 ∂ν

theorem thermalCutSquare_mark (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1) :
    Delay.Mark (Path.law D) (thermalCutSquare D ν) 4 := by
  have h := Moving.xi_sq_int (ν:=ν) hN hρ
  refine ⟨by norm_num,h.integral_prod_right.aestronglyMeasurable,?_⟩
  refine .of_forall fun ω => ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have he (q : Level) : (Thermal.longitudinalResidual D q ω)^2 ≤ 4 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (Thermal.directionBound D q q ω) 2
    rwa [sq_abs,show (2:ℝ)^2=4 by norm_num] at hb
  have hh := integral_mono_of_nonneg (μ:=ν) (.of_forall fun q => sq_nonneg (Thermal.longitudinalResidual D q ω))
    (integrable_const (4:ℝ)) (.of_forall he)
  rw [integral_const,smul_eq_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hν (by norm_num)).trans_eq (one_mul _))

theorem thermalCutSquare_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] :
    (∫ ω, thermalCutSquare D ν ω ∂Path.law D) = ∫ q, longitudinal D q ∂ν := by
  have h : Integrable (Function.uncurry (fun q ω => (Thermal.longitudinalResidual D q ω)^2))
      (ν.prod (Path.law D)) := Moving.xi_sq_int (ν:=ν) hN hρ
  change (∫ ω, ∫ q, (Thermal.longitudinalResidual D q ω)^2 ∂ν ∂Path.law D) = _
  rw [← integral_integral_swap h]
  exact integral_congr_ae (.of_forall (Thermal.longitudinal_eq_native D))

private theorem weightedLongitudinal_fubini (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) :
    Integrable (fun q => weightedLongitudinal D q H) ν ∧
      (∫ q, weightedLongitudinal D q H ∂ν) = ∫ ω, H ω*thermalCutSquare D ν ω ∂Path.law D := by
  have hQ := MomentBound.finitePow (Moving.xi_joint (ν:=ν) hN hρ) 2
  have hI : Integrable (Function.uncurry (fun q ω => H ω*(Thermal.longitudinalResidual D q ω)^2))
      (ν.prod (Path.law D)) := ((hH.comp_snd ν).fun_mul hQ).integrable le_top
  refine ⟨hI.integral_prod_left,?_⟩
  unfold weightedLongitudinal thermalCutSquare
  rw [integral_integral_swap hI]
  simp_rw [integral_const_mul]

theorem weightedCutResidual_row_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ν : Measure Level) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (p : T → Level) (H : T → Path.Point D → ℝ) {C E J₀ Q K : ℝ}
    (hχ : χ.real univ ≤ 1) (hH : Moving.Weight (Path.law D) χ H C E) (hK : 0 ≤ K)
    (hQ : (∫ q, longitudinal D q ∂ν) ≤ Q)
    (hJ : Moving.Majorant χ (fun x => weightedLongitudinal D (p x) (H x)) J₀)
    (f : T → Level → ℝ) (hf : ∀ᵐ z ∂χ, ∀ᵐ q ∂ν,
      |f z q| ≤ K*Real.sqrt (weightedLongitudinal D (p z) (H z))*Real.sqrt (weightedLongitudinal D q (H z))) :
    Moving.Majorant χ (fun z => |∫ q, f z q ∂ν|) (K*(Real.sqrt J₀*Real.sqrt ((C+1)*Q+4*E))) := by
  let Z := thermalCutSquare D ν
  have hCost := hH.toCost hχ
  have hZ : Moving.Majorant χ (fun z => ∫ ω, H z ω*Z ω ∂Path.law D) ((C+1)*Q+4*E) := by
    refine (hCost.fixed (thermalCutSquare_mark D hN hρ ν hν)).enlarge ?_
    change (C+1)*(∫ ω, Z ω ∂Path.law D)+E*4 ≤ _
    rw [thermalCutSquare_mean D hN hρ ν]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ hCost.main) (le_of_eq (mul_comm _ _))
  refine ((sqrtProduct_majorant hJ hZ).scale hK).mono ?_
  filter_upwards [hH.bounded,hf] with z hz hF
  obtain ⟨hi,he⟩ := weightedLongitudinal_fubini D hN hρ ν hz.1
  let J := weightedLongitudinal D (p z) (H z)
  let B := fun q => weightedLongitudinal D q (H z)
  have hB : 0 ≤ᵐ[ν] B := .of_forall fun q => integral_nonneg_of_ae
    (hz.2.mono fun ω hω => mul_nonneg hω (sq_nonneg _))
  have hI : Integrable (fun q => Real.sqrt (B q)) ν := integrable_sqrt hi hB
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hI.const_mul (K*Real.sqrt J)) hF)
  rw [integral_const_mul] at h
  have hB' : (∫ q, Real.sqrt (B q) ∂ν) ≤ Real.sqrt (∫ ω, H z ω*Z ω ∂Path.law D) := by
    have h := integral_sqrt_le_sqrt_mass hi hB
    rw [he] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hν) (Real.sqrt_nonneg _)).trans_eq (by rw [Real.sqrt_one,mul_one]))
  exact h.trans ((mul_le_mul_of_nonneg_left hB' (mul_nonneg hK (Real.sqrt_nonneg _))).trans_eq (mul_assoc _ _ _))

end
end SKSharp.Energy
