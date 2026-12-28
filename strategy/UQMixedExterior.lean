module
public import UQThermalPlacement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

theorem terminalIncrement_abs_le (D : Trial) (q p : Level) (x : Path.Branch D) :
    |terminalIncrement D q p x| ≤ 2 := by
  unfold terminalIncrement
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [Path.unitSpin_norm,mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p x.1)
      (Path.meanNorm D q x.1)).trans_eq (by norm_num)))

theorem terminalIncrement_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q p : Level) : Measurable (terminalIncrement D q p) :=
  (((Path.xMeas hN hρ p).sub (Path.xMeas hN hρ q)).comp measurable_fst).inner
    ((measurable_of_finite (Path.unitSpin D)).comp measurable_snd)

theorem terminalIncrement_earlier_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) :
    (∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z) ≤ 4*physicalThermalSquare D z := by
  let P := Path.branchLaw D z
  have hi (s : Level) : Integrable (fun x => (Path.partner D s x)^2) P := by
    apply Integrable.of_bound ((Energy.partner_measurable D s hN hρ).pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D s x) 2).trans_eq (by norm_num)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hi q).const_mul 2).add ((hi p).const_mul 2)) ?_).trans ?_
  · exact .of_forall fun x => by
      change (terminalIncrement D q p x)^2 ≤ _
      rw [terminalIncrement_eq]
      change (Path.partner D q x-Path.partner D p x)^2 ≤ 2*(Path.partner D q x)^2+2*(Path.partner D p x)^2
      nlinarith [sq_nonneg (Path.partner D q x+Path.partner D p x)]
  · change (∫ x, 2*(Path.partner D q x)^2+2*(Path.partner D p x)^2 ∂P) ≤ _
    rw [integral_add ((hi q).const_mul 2) ((hi p).const_mul 2),integral_const_mul,integral_const_mul]
    linarith only [Energy.retainedExterior_prediction_sq D hN hρ (hzq.trans hqp),
      Energy.retainedExterior_prediction_sq D hN hρ hzq]

def averagedExteriorIncrement (D : Trial) (z q p : Level)
    (G : Path.Branch D → ℝ) : Path.Point D → ℝ :=
  Path.read D z (fun x => G x * terminalIncrement D q p x)

theorem averagedExteriorIncrement_known (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ))) :
    StronglyMeasurable[Path.past D p] (averagedExteriorIncrement D z q p G) := by
  refine Path.read_known hN hρ (hzq.trans hqp) (fun σ => ?_)
  let _ : MeasurableSpace (Path.Point D) := Path.past D p
  have hx := (Energy.x_past D hN hρ p).sub ((Energy.x_past D hN hρ q).mono (Path.pastMono D hqp) le_rfl)
  change Measurable (fun ω => G (ω,σ) * ⟪Path.x D p ω - Path.x D q ω,Path.unitSpin D σ⟫_ℝ)
  exact ((hGq σ).mono (Path.pastMono D hqp) le_rfl).mul (hx.inner measurable_const)

theorem averagedExteriorIncrement_memLp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z q p : Level) {G : Path.Branch D → ℝ} (hG : Measurable G)
    {L : ℝ} (hL : ∀ x, |G x| ≤ L) :
    MemLp (averagedExteriorIncrement D z q p G) ⊤ (Path.law D) := by
  exact MomentBound.boundedKernel (P := Path.law D) (K := Path.draw D z)
    (F := fun x => G x * terminalIncrement D q p x) (by
      refine MemLp.of_bound (hG.mul (terminalIncrement_measurable D hN hρ q p)).aestronglyMeasurable
        (L*2) (.of_forall fun x => ?_)
      simp only [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hL x) (terminalIncrement_abs_le D q p x) (abs_nonneg _)
        ((abs_nonneg _).trans (hL x)))

private theorem terminalIncrement_condExp_zero (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (σ : Configuration D.N) :
    (Path.law D)[(fun ω => terminalIncrement D q p (ω,σ))|Path.past D q] =ᵐ[Path.law D] 0 := by
  let P := Path.law D
  let c := innerSL ℝ (Path.unitSpin D σ)
  let f (r : Level) := c ∘ Path.x D r
  obtain ⟨F,hF,hM⟩ := Path.martingale hN hρ
  have hx : P[Path.x D p|Path.past D q] =ᵐ[P] Path.x D q := by
    rw [← hF q]
    exact hM.condExp_ae_eq hqp
  have hc := c.comp_condExp_comm (m := Path.past D q) (μ := P) (hM.integrable p)
  have hP : P[f p|Path.past D q] =ᵐ[P] f q := hc.symm.trans (hx.fun_comp c)
  have hi (r : Level) : Integrable (f r) P := c.integrable_comp (hM.integrable r)
  have he : (fun ω => terminalIncrement D q p (ω,σ)) = f p - f q := by
    funext ω
    unfold terminalIncrement
    rw [real_inner_comm,inner_sub_right]
    rfl
  have hQ : StronglyMeasurable[Path.past D q] (f q) :=
    c.continuous.comp_stronglyMeasurable (Energy.x_past D hN hρ q).stronglyMeasurable
  rw [he]
  filter_upwards [condExp_sub (hi p) (hi q) (Path.past D q),hP] with ω hω hPω
  change P[f p - f q|Path.past D q] ω = (0:ℝ)
  rw [hω, Pi.sub_apply,hPω,condExp_of_stronglyMeasurable (Path.pastLe hN hρ q) hQ (hi q),sub_self]

theorem averagedExteriorIncrement_condExp_zero (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ))) {L : ℝ}
    (hL : ∀ x, |G x| ≤ L) :
    (Path.law D)[averagedExteriorIncrement D z q p G|Path.past D q] =ᵐ[Path.law D] 0 := by
  let P := Path.law D
  let m := Path.past D q
  let a (σ : Configuration D.N) (ω : Path.Point D) := Path.weight D z σ ω * G (ω,σ)
  let e (σ : Configuration D.N) (ω : Path.Point D) := terminalIncrement D q p (ω,σ)
  let f (σ : Configuration D.N) (ω : Path.Point D) := a σ ω*e σ ω
  have hG (σ : Configuration D.N) : MemLp (fun ω => G (ω,σ)) ⊤ P :=
    MemLp.of_bound ((hGq σ).mono (Path.pastLe hN hρ q) le_rfl).aestronglyMeasurable L
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hL (ω,σ)))
  have hE (σ : Configuration D.N) : MemLp (e σ) ⊤ P :=
    MemLp.of_bound ((terminalIncrement_measurable D hN hρ q p).comp measurable_prodMk_right).aestronglyMeasurable
      2 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D q p (ω,σ)))
  have hA (σ : Configuration D.N) : StronglyMeasurable[m] (a σ) :=
    ((Path.weight_known hN hρ z σ).mono (Path.pastMono D hzq)).mul (hGq σ).stronglyMeasurable
  have hi (σ : Configuration D.N) : Integrable (f σ) P :=
    (Delay.bounded_mul (Delay.bounded_mul (Path.weight_bound D z σ) (hG σ)) (hE σ)).integrable le_top
  have hF (σ : Configuration D.N) : P[f σ|m] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (hA σ) (hi σ) ((hE σ).integrable le_top)).trans ?_
    filter_upwards [terminalIncrement_condExp_zero D hN hρ hqp σ] with ω hw
    change a σ ω * P[e σ|m] ω = (0:ℝ)
    rw [show P[e σ|m] ω = (0:ℝ) from hw,mul_zero]
  have he : averagedExteriorIncrement D z q p G = ∑ σ, f σ := by
    funext ω
    simp only [averagedExteriorIncrement,Path.read_sum,Finset.sum_apply,f,a,e,mul_assoc]
  rw [he]
  refine (condExp_finsetSum (fun σ _ => hi σ) m).trans ?_
  filter_upwards [ae_all_iff.mpr hF] with ω hω
  simp only [Finset.sum_apply,hω,Pi.zero_apply,Finset.sum_const_zero]

theorem averagedExteriorIncrement_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z q p : Level) {G : Path.Branch D → ℝ}
    {L : ℝ} (hL : ∀ x, |G x| ≤ L) :
    (∫ ω, (averagedExteriorIncrement D z q p G ω)^2 ∂Path.law D) ≤
      L^2 * ∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z := by
  let P := Path.law D
  let B := Path.branchLaw D z
  let Z := averagedExteriorIncrement D z q p G
  let E := terminalIncrement D q p
  let J (x : Path.Branch D) := L^2 * (E x)^2
  have hE : Integrable (fun x => (E x)^2) B := by
    refine Integrable.of_bound ((terminalIncrement_measurable D hN hρ q p).pow_const 2).aestronglyMeasurable
      4 (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (terminalIncrement_abs_le D q p x) 2).trans_eq (by norm_num)
  have hJ : Integrable J B := hE.const_mul _
  rw [← integral_const_mul,Measure.integral_compProd hJ]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (MomentBound.integrateKernel hJ) ?_
  refine .of_forall fun ω => ?_
  let Q := Path.draw D z ω
  let F (σ : Configuration D.N) := G (ω,σ) * E (ω,σ)
  have h := MomentBound.jensen (p := 2) (χ := Q) (le_of_eq probReal_univ)
    (F := F) Integrable.of_finite Integrable.of_finite (by decide)
  change Z ω^2 ≤ ∫ σ, J (ω,σ) ∂Q
  refine (show Z ω^2 ≤ ∫ σ, |F σ|^2 ∂Q from by simpa only [Z,averagedExteriorIncrement,Path.read,sq_abs] using h).trans ?_
  refine integral_mono Integrable.of_finite Integrable.of_finite fun σ => ?_
  change |G (ω,σ) * E (ω,σ)|^2 ≤ L^2 * (E (ω,σ))^2
  rw [abs_mul,mul_pow,sq_abs (E (ω,σ))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hL (ω,σ)) 2) (sq_nonneg _)

end
end SKSharp.UpperFlank
