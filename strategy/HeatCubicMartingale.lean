module
public import EnergyResolvedArm
public import EnergyArmIntegral

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Energy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {m : MeasurableSpace Ω}

theorem weighted_increment_zero (hm : m ≤ mΩ) {F G W : Ω → ℝ} (hF : MemLp F ⊤ P) (hG : MemLp G ⊤ P)
    (hW : StronglyMeasurable[m] W) (hWb : MemLp W ⊤ P)
    (hTower : P[F|m]=ᵐ[P] G) : (∫ ω,W ω*(F ω-G ω) ∂P)=0 := by
  have h := integrated_weighted_condExp hm (hF.integrable le_top) hW ((hWb.fun_mul (r := ⊤) hF).integrable le_top)
  have h' : (∫ ω,W ω*G ω ∂P)=∫ ω,W ω*F ω ∂P :=
    (integral_congr_ae (hTower.mono fun ω hω => congrArg (W ω*·) hω.symm)).trans h
  simp_rw [mul_sub]
  rw [integral_sub ((hWb.fun_mul (r := ⊤) hF).integrable le_top) ((hWb.fun_mul (r := ⊤) hG).integrable le_top),← h',sub_self]

theorem conditional_pair_change (hm : m ≤ mΩ) {F₀ F₁ G₀ G₁ W : Ω → ℝ}
    (hF₀ : MemLp F₀ ⊤ P) (hF₁ : MemLp F₁ ⊤ P) (hG₀ : MemLp G₀ ⊤ P) (hG₁ : MemLp G₁ ⊤ P)
    (hW : StronglyMeasurable[m] W) (hWb : MemLp W ⊤ P)
    (hG₀m : StronglyMeasurable[m] G₀) (hG₁m : StronglyMeasurable[m] G₁)
    (h₀ : P[F₀|m]=ᵐ[P] G₀) (h₁ : P[F₁|m]=ᵐ[P] G₁) :
    (∫ ω,W ω*(F₀ ω*F₁ ω-G₀ ω*G₁ ω) ∂P) =
      ∫ ω,W ω*(F₀ ω-G₀ ω)*(F₁ ω-G₁ ω) ∂P := by
  let A ω := W ω*(F₀ ω-G₀ ω)*(F₁ ω-G₁ ω)
  let B ω := (W ω*G₁ ω)*(F₀ ω-G₀ ω)
  let C ω := (W ω*G₀ ω)*(F₁ ω-G₁ ω)
  have hA : Integrable A P := ((hWb.fun_mul (r := ⊤) (hF₀.sub hG₀)).fun_mul (r := ⊤) (hF₁.sub hG₁)).integrable le_top
  have hB : Integrable B P := ((hWb.fun_mul (r := ⊤) hG₁).fun_mul (r := ⊤) (hF₀.sub hG₀)).integrable le_top
  have hC : Integrable C P := ((hWb.fun_mul (r := ⊤) hG₀).fun_mul (r := ⊤) (hF₁.sub hG₁)).integrable le_top
  have hb : (∫ ω,B ω ∂P)=0 := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm hF₀ hG₀ (hW.mul hG₁m) (hWb.fun_mul (r := ⊤) hG₁) h₀
  have hc : (∫ ω,C ω ∂P)=0 := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm hF₁ hG₁ (hW.mul hG₀m) (hWb.fun_mul (r := ⊤) hG₀) h₁
  calc
    _ = ∫ ω,A ω+(B ω+C ω) ∂P := integral_congr_ae (.of_forall fun ω => by unfold A B C; ring)
    _ = _ := by
      have hh := integral_add hA (hB.add hC)
      simp only [Pi.add_apply] at hh
      rw [hh,integral_add hB hC,hb,hc,zero_add,add_zero]

private theorem cubic_factor_identity (f₀ f₁ f₂ g₀ g₁ g₂ : ℝ) :
    f₀*f₁*f₂-g₀*g₁*g₂ =
      (f₀-g₀)*(f₁-g₁)*f₂ + (f₀-g₀)*(f₂-g₂)*g₁ + (f₁-g₁)*(f₂-g₂)*g₀ +
      ((g₁*g₂)*(f₀-g₀)+(g₀*g₂)*(f₁-g₁)+(g₀*g₁)*(f₂-g₂)) := by ring

theorem conditional_triple_change (hm : m ≤ mΩ) (F G : Fin 3 → Ω → ℝ) (W : Ω → ℝ)
    (hF : ∀ i, MemLp (F i) ⊤ P) (hG : ∀ i, MemLp (G i) ⊤ P)
    (hW : StronglyMeasurable[m] W) (hWb : MemLp W ⊤ P)
    (hGm : ∀ i, StronglyMeasurable[m] (G i)) (hTower : ∀ i, P[F i|m]=ᵐ[P] G i) :
    (∫ ω,W ω*(F 0 ω*F 1 ω*F 2 ω-G 0 ω*G 1 ω*G 2 ω) ∂P) =
      ∫ ω,W ω*((F 0 ω-G 0 ω)*(F 1 ω-G 1 ω)*F 2 ω +
        (F 0 ω-G 0 ω)*(F 2 ω-G 2 ω)*G 1 ω +
        (F 1 ω-G 1 ω)*(F 2 ω-G 2 ω)*G 0 ω) ∂P := by
  let Δ (i : Fin 3) (ω : Ω) := F i ω-G i ω
  let R ω := W ω*(Δ 0 ω*Δ 1 ω*F 2 ω + Δ 0 ω*Δ 2 ω*G 1 ω + Δ 1 ω*Δ 2 ω*G 0 ω)
  let A ω := (W ω*(G 1 ω*G 2 ω))*Δ 0 ω
  let B ω := (W ω*(G 0 ω*G 2 ω))*Δ 1 ω
  let C ω := (W ω*(G 0 ω*G 1 ω))*Δ 2 ω
  have hΔ (i : Fin 3) : MemLp (Δ i) ⊤ P := (hF i).sub (hG i)
  have hR : Integrable R P :=
    (hWb.fun_mul (r := ⊤) ((((hΔ 0).fun_mul (r := ⊤) (hΔ 1)).fun_mul (r := ⊤) (hF 2)).add
      (((hΔ 0).fun_mul (r := ⊤) (hΔ 2)).fun_mul (r := ⊤) (hG 1)) |>.add (((hΔ 1).fun_mul (r := ⊤) (hΔ 2)).fun_mul (r := ⊤) (hG 0)))).integrable le_top
  have hA : Integrable A P := ((hWb.fun_mul (r := ⊤) ((hG 1).fun_mul (r := ⊤) (hG 2))).fun_mul (r := ⊤) (hΔ 0)).integrable le_top
  have hB : Integrable B P := ((hWb.fun_mul (r := ⊤) ((hG 0).fun_mul (r := ⊤) (hG 2))).fun_mul (r := ⊤) (hΔ 1)).integrable le_top
  have hC : Integrable C P := ((hWb.fun_mul (r := ⊤) ((hG 0).fun_mul (r := ⊤) (hG 1))).fun_mul (r := ⊤) (hΔ 2)).integrable le_top
  have ha : (∫ ω,A ω ∂P)=0 := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm (hF 0) (hG 0)
    (hW.mul ((hGm 1).mul (hGm 2))) (hWb.fun_mul (r := ⊤) ((hG 1).fun_mul (r := ⊤) (hG 2))) (hTower 0)
  have hb : (∫ ω,B ω ∂P)=0 := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm (hF 1) (hG 1)
    (hW.mul ((hGm 0).mul (hGm 2))) (hWb.fun_mul (r := ⊤) ((hG 0).fun_mul (r := ⊤) (hG 2))) (hTower 1)
  have hc : (∫ ω,C ω ∂P)=0 := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm (hF 2) (hG 2)
    (hW.mul ((hGm 0).mul (hGm 1))) (hWb.fun_mul (r := ⊤) ((hG 0).fun_mul (r := ⊤) (hG 1))) (hTower 2)
  calc
    _ = ∫ ω,R ω+(A ω+(B ω+C ω)) ∂P := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      rw [cubic_factor_identity]
      unfold R A B C Δ
      ring
    _ = _ := by
      have hh := integral_add hR (hA.add (hB.add hC))
      have hi := integral_add hA (hB.add hC)
      simp only [Pi.add_apply] at hh hi
      rw [hh,hi,integral_add hB hC]
      simp only [ha,hb,hc,add_zero]
      rfl

theorem increment_energy (hm : m ≤ mΩ) {F G : Ω → ℝ} (hF : MemLp F ⊤ P) (hG : MemLp G ⊤ P)
    (hGm : StronglyMeasurable[m] G) (hTower : P[F|m]=ᵐ[P] G) :
    (∫ ω,(F ω-G ω)^2 ∂P) = (∫ ω,F ω^2 ∂P)-(∫ ω,G ω^2 ∂P) := by
  have h₀ := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm hF hG hGm hG hTower
  have h₁ : Integrable (fun ω => F ω^2) P := by
    simpa only [pow_two] using ((hF.fun_mul (r := ⊤) hF).integrable le_top)
  have h₂ : Integrable (fun ω => G ω^2) P := by
    simpa only [pow_two] using ((hG.fun_mul (r := ⊤) hG).integrable le_top)
  have h₃ : Integrable (fun ω => G ω*(F ω-G ω)) P := (hG.fun_mul (r := ⊤) (hF.sub hG)).integrable le_top
  calc
    _ = ∫ ω,(F ω^2-G ω^2)-2*(G ω*(F ω-G ω)) ∂P :=
      integral_congr_ae (.of_forall fun ω => by ring)
    _ = _ := by
      have hh := integral_sub (h₁.sub h₂) (h₃.const_mul 2)
      simp only [Pi.sub_apply] at hh
      rw [hh,integral_sub h₁ h₂,integral_const_mul,h₀,mul_zero,sub_zero]

end
end SKSharp.Heat.Cubic
