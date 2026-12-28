module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open Set Filter MeasureTheory
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 475000
set_option backward.isDefEq.respectTransparency false

theorem past_ae_le_of_tested {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F G : Ω → ℝ} (hFm : StronglyMeasurable[m] F)
    (hGm : StronglyMeasurable[m] G) (hF : Integrable F P) (hG : Integrable G P)
    (h : ∀ E, MeasurableSet[m] E → (∫ ω in E,F ω ∂P) ≤ ∫ ω in E,G ω ∂P) : F ≤ᵐ[P] G := by
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le (hF.trim hm hFm) (hG.trim hm hGm)
  intro E hE _
  rw [← setIntegral_trim hm hFm hE,← setIntegral_trim hm hGm hE]
  exact h E hE

theorem condExp_le_const_of_tested {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F : Ω → ℝ} (hF : Integrable F P) (C : ℝ)
    (h : ∀ E, MeasurableSet[m] E → (∫ ω in E,F ω ∂P) ≤ C*P.real E) :
    P[F|m] ≤ᵐ[P] (fun _ => C) := by
  refine past_ae_le_of_tested hm stronglyMeasurable_condExp stronglyMeasurable_const
    integrable_condExp (integrable_const C) ?_
  intro E hE
  rw [setIntegral_condExp hm hF hE,setIntegral_const,smul_eq_mul,mul_comm]
  exact h E hE

theorem le_condExp_of_tested {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F G : Ω → ℝ} (hFm : StronglyMeasurable[m] F)
    (hF : Integrable F P) (hG : Integrable G P)
    (h : ∀ E, MeasurableSet[m] E → (∫ ω in E,F ω ∂P) ≤ ∫ ω in E,G ω ∂P) :
    F ≤ᵐ[P] P[G|m] := by
  refine past_ae_le_of_tested hm hFm stronglyMeasurable_condExp hF integrable_condExp ?_
  intro E hE
  rw [setIntegral_condExp hm hG hE]
  exact h E hE

theorem integral_past_mul_le_of_tested {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F W : Ω → ℝ} (hF : Integrable F P)
    (hWm : StronglyMeasurable[m] W) (hWn : ∀ ω, 0 ≤ W ω) (hI : Integrable (W*F) P)
    (hW : Integrable W P) (C : ℝ) (h : ∀ E, MeasurableSet[m] E → (∫ ω in E,F ω ∂P) ≤ C*P.real E) :
    (∫ ω,W ω*F ω ∂P) ≤ C * ∫ ω,W ω ∂P := by
  have hCE := condExp_le_const_of_tested hm hF C h
  have hEq : (∫ ω, W ω*F ω ∂P) = ∫ ω,W ω*P[F|m] ω ∂P := by
    rw [show (fun ω => W ω*F ω) = W*F from rfl,← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hWm hI hF)
  rw [hEq,← integral_const_mul]
  have hIC : Integrable (fun ω => W ω*P[F|m] ω) P :=
    integrable_condExp.congr (condExp_mul_of_stronglyMeasurable_left hWm hI hF)
  exact integral_mono_ae hIC (hW.const_mul C) (hCE.mono fun ω hω => by
    change W ω*P[F|m] ω ≤ C*W ω
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hω (hWn ω))

theorem subprob_pow_sum_le {ι : Type*} [Fintype ι] (k : ℕ) (hk : 0 < k) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ 1) (hx : ∀ i, 0 ≤ x i) :
    (∑ i,w i*x i)^k ≤ ∑ i,w i*(x i)^k := by
  let W : Option ι → ℝ := fun i => i.elim (1-∑ j,w j) w
  let X : Option ι → ℝ := fun i => i.elim 0 x
  have hW (i : Option ι) : 0 ≤ W i := by cases i <;> simp [W,hw,sub_nonneg.mpr hs]
  have hX (i : Option ι) : 0 ≤ X i := by cases i <;> simp [X,hx]
  have hS : (∑ i,W i) = 1 := by rw [Fintype.sum_option]; simp [W]
  have h := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.univ) (fun i _ => hW i)
    hS (fun i _ => show X i ∈ Ici (0:ℝ) from hX i)
  simpa only [Fintype.sum_option,W,X,Option.elim_none,Option.elim_some,smul_eq_mul,
    mul_zero,zero_add,zero_pow hk.ne'] using h

end
end SKSharp.Energy
