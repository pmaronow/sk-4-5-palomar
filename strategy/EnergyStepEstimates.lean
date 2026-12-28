module
public import Mathlib

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000

theorem compensatedIncrement_bound {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {p : ENNReal} (hp : 1 ≤ p) (X₀ X₁ R L : Ω → E) (hX₁ : MemLp X₁ p P)
    (hR : MemLp R p P) (hL : MemLp L p P) (hRm : StronglyMeasurable[m] R)
    (hCE : P[X₁ | m] =ᵐ[P] X₀) (hLCE : P[L | m] =ᵐ[P] 0) :
    lpNorm (X₁-X₀-L) p P ≤ 2*lpNorm (X₁-R-L) p P := by
  let E₁ := X₁-R-L
  have hE := (hX₁.sub hR).sub hL
  have hI := condExp_sub ((hX₁.sub hR).integrable hp) (hL.integrable hp) m
  have hJ := condExp_sub (hX₁.integrable hp) (hR.integrable hp) m
  have hK := condExp_of_stronglyMeasurable hm hRm (hR.integrable hp)
  have hEq : X₁-X₀-L =ᵐ[P] E₁ - P[E₁ | m] := by
    filter_upwards [hI,hJ,hCE,hLCE] with ω h_i h_j h_k h_l
    dsimp only [E₁]
    simp only [Pi.sub_apply,h_i,h_j,h_k,h_l,hK,Pi.zero_apply,sub_zero]
    abel
  rw [← toReal_eLpNorm,eLpNorm_congr_ae hEq,toReal_eLpNorm]
  exact (lpNorm_sub_le hE hp).trans (by linarith only [hE.lpNorm_condExp_le_lpNorm (m := m) hp])

private theorem integrable_norm_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => ‖f ω‖*‖g ω‖) P := by
  exact hf.norm.integrable_mul hg.norm

theorem integral_norm_product_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, ‖f ω‖*‖g ω‖ ∂P) ≤ lpNorm f 2 P * lpNorm g 2 P := by
  have hf' : MemLp f (ENNReal.ofReal 2) P := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) P := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,one_div] using h

theorem integral_weighted_cross_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H X Y U V : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ ω ∂P, ‖H ω‖ ≤ B)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |∫ ω, H ω*(X ω*Y ω-U ω*V ω) ∂P| ≤
      B*(lpNorm X 2 P * lpNorm (Y-V) 2 P + lpNorm (X-U) 2 P * lpNorm V 2 P) := by
  have h₁ := integrable_norm_product hX (hY.sub hV)
  have h₂ := integrable_norm_product (hX.sub hU) hV
  let A := fun ω => ‖X ω‖*‖(Y-V) ω‖
  let B' := fun ω => ‖(X-U) ω‖*‖V ω‖
  let g := fun ω => H ω*(X ω*Y ω-U ω*V ω)
  have hMaj : Integrable (fun ω => B*(A ω+B' ω)) P := (h₁.add h₂).const_mul B
  have ha : ∀ᵐ ω ∂P, ‖g ω‖ ≤ B*(A ω+B' ω) := by
    filter_upwards [hb] with ω hω
    dsimp only [g,A,B',Pi.sub_apply]
    rw [show X ω*Y ω-U ω*V ω = X ω*(Y ω-V ω)+(X ω-U ω)*V ω by ring,norm_mul]
    apply mul_le_mul hω
    · exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
    · exact norm_nonneg _
    · exact hB
  calc
    _ ≤ ∫ ω, B*(A ω+B' ω) ∂P := norm_integral_le_of_norm_le hMaj ha
    _ = B*((∫ ω,A ω ∂P)+(∫ ω,B' ω ∂P)) := by rw [integral_const_mul,integral_add h₁ h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (integral_norm_product_le hX (hY.sub hV)) (integral_norm_product_le (hX.sub hU) hV)) hB

theorem integral_weighted_square_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H π₀ π₁ X U : Ω → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ᵐ ω ∂P, ‖H ω‖ ≤ B) (hc : ∀ᵐ ω ∂P, ‖π₁ ω‖ ≤ C)
    (hπ : MemLp (π₁-π₀) 2 P) (hX : MemLp X 2 P) (hU : MemLp U 2 P)
    (hU2 : MemLp (fun ω => U ω^2) 2 P) :
    |∫ ω, H ω*(π₁ ω*(X ω)^2-π₀ ω*(U ω)^2) ∂P| ≤
      B*(C*(lpNorm X 2 P+lpNorm U 2 P)*lpNorm (X-U) 2 P +
        lpNorm (π₁-π₀) 2 P * lpNorm (fun ω => U ω^2) 2 P) := by
  let A := fun ω => ‖(X+U) ω‖*‖(X-U) ω‖
  let G := fun ω => ‖(π₁-π₀) ω‖*‖U ω^2‖
  have hA : Integrable A P := integrable_norm_product (hX.add hU) (hX.sub hU)
  have hG : Integrable G P := integrable_norm_product hπ hU2
  have hw : (∫ ω, A ω ∂P) ≤ (lpNorm X 2 P+lpNorm U 2 P)*lpNorm (X-U) 2 P :=
    (integral_norm_product_le (hX.add hU) (hX.sub hU)).trans
      (mul_le_mul_of_nonneg_right (lpNorm_add_le (g := U) hX (by norm_num)) lpNorm_nonneg)
  have hv : (∫ ω, G ω ∂P) ≤ lpNorm (π₁-π₀) 2 P*lpNorm (fun ω => U ω^2) 2 P :=
    integral_norm_product_le hπ hU2
  calc
    _ ≤ ∫ ω, B*(C*A ω+G ω) ∂P := by
      let L := fun ω => H ω*(π₁ ω*(X ω)^2-π₀ ω*(U ω)^2)
      have hI : Integrable (fun ω => B*(C*A ω+G ω)) P := ((hA.const_mul C).add hG).const_mul B
      change ‖∫ ω, L ω ∂P‖ ≤ _
      apply norm_integral_le_of_norm_le hI
      dsimp only [L]
      filter_upwards [hb,hc] with ω hω hcω
      rw [show π₁ ω * (X ω)^2 - π₀ ω * (U ω)^2 =
        π₁ ω * ((X ω+U ω)*(X ω-U ω)) + (π₁ ω-π₀ ω)*(U ω)^2 by ring,norm_mul]
      apply mul_le_mul hω _ (norm_nonneg _) hB
      refine (norm_add_le _ _).trans ?_
      simp only [A,G,norm_mul,Pi.add_apply,Pi.sub_apply]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hcω
        (mul_nonneg (norm_nonneg (X ω + U ω)) (norm_nonneg (X ω - U ω)))) _
    _ = B*(C*(∫ ω,A ω ∂P)+(∫ ω,G ω ∂P)) := by
      rw [integral_const_mul, integral_add (hA.const_mul C) hG,integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_left hw hC).trans_eq (by ring)) hv) hB

end
end SKSharp.Energy
