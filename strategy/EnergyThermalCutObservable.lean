module
public import EnergyThermalCutResidual
public import ShortThermalNativeLaterPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

def cutObservableSquare {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Level)
    (F : Level → Ω → ℝ) (ω : Ω) : ℝ := ∫ q, (F q ω)^2 ∂ν

theorem cutObservableSquare_mark {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Level) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) {F : Level → Ω → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hB : 0 < B) (hFb : ∀ q ω, |F q ω| ≤ B) :
    Delay.Mark P (cutObservableSquare ν F) (B^2) := by
  have hPow : Measurable (fun z : Level × Ω => (F z.1 z.2)^2) := hF.pow_const 2
  refine ⟨sq_pos_of_pos hB,hPow.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable,?_⟩
  refine .of_forall fun ω => ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have hb (q : Level) : (F q ω)^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F q ω)) (hFb q ω) 2
  have h := integral_mono_of_nonneg (μ:=ν) (.of_forall fun q => sq_nonneg (F q ω))
    (integrable_const (B^2)) (.of_forall hb)
  rw [integral_const,smul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hν (sq_nonneg B)).trans_eq (one_mul _))

theorem cutObservableSquare_pairing {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Level) [IsFiniteMeasure ν]
    {F : Level → Ω → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hFb : ∀ q ω, |F q ω| ≤ B)
    {H : Ω → ℝ} (hH : MemLp H ⊤ P) :
    Integrable (fun q => ∫ ω, H ω*(F q ω)^2 ∂P) ν ∧
    (∫ q, ∫ ω, H ω*(F q ω)^2 ∂P ∂ν) = ∫ ω, H ω*cutObservableSquare ν F ω ∂P := by
  have hLp : MemLp (fun z : Level × Ω => (F z.1 z.2)^2) ⊤ (ν.prod P) :=
    MemLp.of_bound (hF.pow_const 2).aestronglyMeasurable (B^2) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb z.1 z.2) 2)
  have hI : Integrable (Function.uncurry (fun q ω => H ω*(F q ω)^2)) (ν.prod P) :=
    ((hH.comp_snd ν).fun_mul hLp).integrable le_top
  refine ⟨hI.integral_prod_left,?_⟩
  unfold cutObservableSquare
  rw [integral_integral_swap hI]
  simp_rw [integral_const_mul]

theorem weightedCutObservable_row_majorant {T : Type*} [MeasurableSpace T]
    {χ : Measure T} [IsFiniteMeasure χ] (D : Trial)
    (ν : Measure Level) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (J : T → ℝ) (H : T → Path.Point D → ℝ) {C E J₀ Q K B : ℝ}
    (hχ : χ.real univ ≤ 1) (hH : Moving.Weight (Path.law D) χ H C E) (hK : 0 ≤ K)
    {F : Level → Path.Point D → ℝ} (hF : Measurable (Function.uncurry F)) (hB : 0 < B)
    (hFb : ∀ q ω, |F q ω| ≤ B)
    (hQ : (∫ q, ∫ ω, (F q ω)^2 ∂Path.law D ∂ν) ≤ Q) (hJ : Moving.Majorant χ J J₀)
    (f : T → Level → ℝ)
    (hf : ∀ᵐ z ∂χ, ∀ᵐ q ∂ν, |f z q| ≤ K*√(J z)*√(∫ ω, H z ω*(F q ω)^2 ∂Path.law D)) :
    Moving.Majorant χ (fun z => |∫ q, f z q ∂ν|) (K*(√J₀*√((C+1)*Q+B^2*E))) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let P := Path.law D
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let Z := cutObservableSquare ν F
  have hCost := hH.toCost hχ
  have hZ : Moving.Majorant χ (fun z => ∫ ω, H z ω*Z ω ∂Path.law D) ((C+1)*Q+B^2*E) := by
    refine (hCost.fixed (cutObservableSquare_mark P ν hν hF hB hFb)).enlarge ?_
    change (C+1)*(∫ ω, Z ω ∂Path.law D)+E*B^2 ≤ _
    have hPair := (cutObservableSquare_pairing P ν hF hFb (memLp_const (1:ℝ))).2
    simp only [one_mul] at hPair
    change (∫ q, ∫ ω, (F q ω)^2 ∂Path.law D ∂ν) = ∫ ω, Z ω ∂Path.law D at hPair
    rw [← hPair]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ hCost.main) (le_of_eq (mul_comm _ _))
  refine ((sqrtProduct_majorant hJ hZ).scale hK).mono ?_
  filter_upwards [hH.bounded,hf] with z hz hFz
  obtain ⟨hi,he⟩ := cutObservableSquare_pairing P ν hF hFb hz.1
  let A := fun q => ∫ ω, H z ω*(F q ω)^2 ∂Path.law D
  have hA : 0 ≤ᵐ[ν] A := .of_forall fun q => integral_nonneg_of_ae
    (hz.2.mono fun ω hω => mul_nonneg hω (sq_nonneg _))
  have hI : Integrable (fun q => √(A q)) ν := integrable_sqrt hi hA
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hI.const_mul (K*√(J z))) hFz)
  rw [integral_const_mul] at h
  have hA' : (∫ q, √(A q) ∂ν) ≤ √(∫ ω, H z ω*Z ω ∂Path.law D) := by
    have h := integral_sqrt_le_sqrt_mass hi hA
    rw [he] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hν) (Real.sqrt_nonneg _)).trans_eq (by rw [Real.sqrt_one,mul_one]))
  exact h.trans ((mul_le_mul_of_nonneg_left hA' (mul_nonneg hK (Real.sqrt_nonneg _))).trans_eq (mul_assoc _ _ _))

end
end SKSharp.Energy
