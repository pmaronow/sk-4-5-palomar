module
public import HeatCubicMartingale
public import HeatCubicWindow

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace SKSharp.Heat.Cubic
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {m : MeasurableSpace Ω}

theorem weighted_increment_energy (hm : m ≤ mΩ) {F G W : Ω → ℝ} (hF : MemLp F ⊤ P) (hG : MemLp G ⊤ P)
    (hW : StronglyMeasurable[m] W) (hWb : MemLp W ⊤ P)
    (hGm : StronglyMeasurable[m] G) (hTower : P[F|m]=ᵐ[P] G) :
    (∫ ω,W ω*(F ω-G ω)^2 ∂P) =
      (∫ ω,W ω*F ω^2 ∂P)-(∫ ω,W ω*G ω^2 ∂P) := by
  have h₀ : (∫ ω,(W ω*G ω)*(F ω-G ω) ∂P)=0 :=
    weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm hF hG (hW.mul hGm)
      (hWb.fun_mul (r := ⊤) hG) hTower
  have h₁ : Integrable (fun ω => W ω*F ω^2) P := by
    simpa only [pow_two] using (hWb.fun_mul (r := ⊤) (hF.fun_mul (r := ⊤) hF)).integrable le_top
  have h₂ : Integrable (fun ω => W ω*G ω^2) P := by
    simpa only [pow_two] using (hWb.fun_mul (r := ⊤) (hG.fun_mul (r := ⊤) hG)).integrable le_top
  have h₃ : Integrable (fun ω => (W ω*G ω)*(F ω-G ω)) P :=
    ((hWb.fun_mul (r := ⊤) hG).fun_mul (r := ⊤) (hF.sub hG)).integrable le_top
  calc
    _ = ∫ ω,(W ω*F ω^2-W ω*G ω^2)-2*((W ω*G ω)*(F ω-G ω)) ∂P :=
      integral_congr_ae (.of_forall fun ω => by ring)
    _ = _ := by
      have hh := integral_sub (h₁.sub h₂) (h₃.const_mul 2)
      simp only [Pi.sub_apply] at hh
      rw [hh,integral_sub h₁ h₂,integral_const_mul,h₀,mul_zero,sub_zero]

variable {I : Type*} [Preorder I]

def projectionEnergy (P : Measure Ω) (m : I → MeasurableSpace Ω) (F W : Ω → ℝ) (a : I) : ℝ :=
  ∫ ω,W ω*(P[F|m a] ω)^2 ∂P

omit [IsFiniteMeasure P] [Preorder I] in
theorem projectionEnergy_nonneg (m : I → MeasurableSpace Ω) (F : Ω → ℝ) {W : Ω → ℝ}
    (hW : 0≤ᵐ[P] W) (a : I) : 0 ≤ projectionEnergy P m F W a :=
  integral_nonneg_of_ae (hW.mono fun _ h => mul_nonneg h (sq_nonneg _))

set_option backward.isDefEq.respectTransparency false in
omit [Preorder I] in
theorem projectionEnergy_le (m : I → MeasurableSpace Ω) (hm : ∀ a,m a ≤ mΩ)
    {F W : Ω → ℝ} (hF : MemLp F ⊤ P) (hW : ∀ a,StronglyMeasurable[m a] W)
    (hWb : MemLp W ⊤ P) (hW₀ : 0≤ᵐ[P] W) (a : I) :
    projectionEnergy P m F W a≤∫ ω,W ω*F ω^2 ∂P := by
  have h := weighted_increment_energy (mΩ := mΩ) (m := m a) (P := P) (hm a) hF
    (hF.condExp le_top) (hW a) hWb stronglyMeasurable_condExp (ae_eq_refl _)
  exact sub_nonneg.mp (h ▸ integral_nonneg_of_ae (hW₀.mono fun ω h => mul_nonneg h (sq_nonneg _)))

set_option backward.isDefEq.respectTransparency false in
theorem projectionEnergy_increment (m : I → MeasurableSpace Ω) (hm : ∀ a,m a ≤ mΩ)
    (hm' : Monotone m) {F W : Ω → ℝ} (hF : MemLp F ⊤ P)
    (hW : ∀ a,StronglyMeasurable[m a] W) (hWb : MemLp W ⊤ P)
    {a b : I} (hab : a≤b) :
    (∫ ω,W ω*(P[F|m b] ω-P[F|m a] ω)^2 ∂P) =
      projectionEnergy P m F W b-projectionEnergy P m F W a :=
  weighted_increment_energy (mΩ := mΩ) (m := m a) (P := P) (hm a)
    (hF.condExp le_top) (hF.condExp le_top) (hW a) hWb stronglyMeasurable_condExp
    (condExp_condExp_of_le (hm' hab) (hm b))

theorem projectionEnergy_mono (m : I → MeasurableSpace Ω) (hm : ∀ a,m a ≤ mΩ)
    (hm' : Monotone m) {F W : Ω → ℝ} (hF : MemLp F ⊤ P)
    (hW : ∀ a,StronglyMeasurable[m a] W) (hWb : MemLp W ⊤ P) (hW₀ : 0≤ᵐ[P] W) :
    Monotone (projectionEnergy P m F W) := by
  intro a b hab
  apply sub_nonneg.mp
  rw [←projectionEnergy_increment m hm hm' hF hW hWb hab]
  exact integral_nonneg_of_ae (hW₀.mono fun ω h => mul_nonneg h (sq_nonneg _))

theorem movingProjection_energy (m : ℝ → MeasurableSpace Ω) (hm : ∀ a,m a ≤ mΩ)
    (hm' : Monotone m) {a b s h : ℝ} (hab : a≤b) (hh : 0≤h)
    {χ : Measure ℝ} (hχ : χ≤volume.restrict (Ioc a b))
    {F W : Ω → ℝ} (hF : MemLp F ⊤ P)
    (hW : ∀ a,StronglyMeasurable[m a] W) (hWb : MemLp W ⊤ P) (hW₀ : 0≤ᵐ[P] W) :
    (∫ x,∫ ω,W ω*(P[F|m (x+s+h)] ω-P[F|m (x+s)] ω)^2 ∂P ∂χ) ≤ h*(∫ ω,W ω*F ω^2 ∂P) := by
  have h (x : ℝ) := projectionEnergy_increment m hm hm' hF hW hWb (a := x+s) (b := x+s+h) (le_add_of_nonneg_right hh)
  simp_rw [h]
  exact slidingMonotone_measure hab hh hχ (projectionEnergy P m F W)
    (projectionEnergy_mono m hm hm' hF hW hWb hW₀) (projectionEnergy_nonneg m F hW₀)
    (projectionEnergy_le m hm hF hW hWb hW₀)

end
end SKSharp.Heat.Cubic
