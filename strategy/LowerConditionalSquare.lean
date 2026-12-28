module
public import LowerProjectionTail
public import SKUpper.Assemblies.II.SpinCovarianceProcess
public import Mathlib.Probability.CondVar

@[expose] public section

open MeasureTheory ProbabilityTheory SKUpper QuantitativePaper Set
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1200000

def covarianceForm (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  (∑ i : Fin D.N, ∑ j : Fin D.N, spinCovariance D q ω.1 i j*v i*v j)/(D.N:ℝ)

theorem covarianceForm_uncurry (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Field D.N × Point D =>
      covarianceForm D z.1 z.2.1 z.2.2) := by
  have hcov := jointRestartCovariance_of_deps shiftedRestartSpinContinuity_of_deps D hρ
  have hcast : Measurable (fun ω : Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  let T : Level × Field D.N × Point D → Level × Sample D := fun z => (z.1,z.2.2)
  have hT : Measurable T :=
    measurable_fst.prodMk (hcast.comp (measurable_snd.comp measurable_snd))
  have hv : Measurable (fun z : Level × Field D.N × Point D => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hcoord (i : Fin D.N) : Measurable (fun z : Level × Field D.N × Point D => z.2.1 i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hv
  unfold covarianceForm
  refine (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))).div_const _
  exact (((hcov i j).comp hT).mul (hcoord i)).mul (hcoord j)

private theorem score_eq_inner (D : Trial) (V : Point D → Field D.N) (ω : Point D) :
    score D V ω = ⟪V ω,spin D ω⟫_ℝ := by
  change fieldDot (V ω) ω.2 / Real.sqrt D.N = ⟪V ω,(Real.sqrt (D.N:ℝ))⁻¹ • spinVector ω.2⟫_ℝ
  rw [real_inner_smul_right,div_eq_inv_mul]
  congr 1
  simp only [fieldDot,spinVector,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]

private theorem normalized_square_expansion (D : Trial) (v : Field D.N) (f : Fin D.N → ℝ) :
    ((∑ i, v i*f i) / Real.sqrt (D.N:ℝ))^2 =
      (D.N:ℝ)⁻¹ * ∑ p : Fin D.N × Fin D.N, (v p.1*v p.2)*(f p.1*f p.2) := by
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_inv_mul]
  congr 1
  rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem condExp_projected_square {D : Trial} {q : Level} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {V : Point D → Field D.N} (hV : Measurable[past D q] V) (hB : ∀ ω, ‖V ω‖ ≤ 1) :
    (law D)[(fun ω => ⟪V ω,residual D q ω⟫_ℝ^2) | past D q] =ᵐ[law D]
      fun ω => covarianceForm D q (V ω) ω := by
  let P := law D
  let B := fun p : Fin D.N × Fin D.N => fun ω : Point D => V ω p.1 * V ω p.2
  let X := fun p : Fin D.N × Fin D.N => fun ω : Point D =>
    Paper.spinSign (ω.2 p.1)*Paper.spinSign (ω.2 p.2)
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hq := pastLe hN hρ q
  have hcast : Measurable (fun ω : Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hs : Measurable (spin D) := by
    exact (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
      (measurable_snd.comp hcast)
  have hVg := hV.mono hq le_rfl
  have hvm (i : Fin D.N) := (EuclideanSpace.proj i).continuous.measurable.comp hV
  have hbi (i : Fin D.N) (ω : Point D) : |V ω i| ≤ 1 := (PiLp.norm_apply_le _ _).trans (hB ω)
  have hSm : Measurable (score D V) := by
    rw [funext (score_eq_inner D V)]
    exact hVg.inner hs
  have hSb (ω : Point D) : ‖score D V ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,score_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (by rw [spinNorm,mul_one]; exact hB ω)
  have hSLp : MemLp (score D V) ⊤ P := MemLp.of_bound hSm.aestronglyMeasurable 1 (.of_forall hSb)
  have hS : MemLp (score D V) 2 P := hSLp.mono_exponent le_top
  have hXm (p : Fin D.N × Fin D.N) : Measurable (X p) :=
    (measurable_of_finite (fun σ : Configuration D.N =>
      Paper.spinSign (σ p.1)*Paper.spinSign (σ p.2))).comp (measurable_snd.comp hcast)
  have hXb (p : Fin D.N × Fin D.N) (ω : Point D) : ‖X p ω‖ ≤ 1 := by
    simp [X,Real.norm_eq_abs]
  have hlin := FourPapersCommon.condExp_bounded_random_linear (P:=P) (past D q) hq B X
    (fun p => ((hvm p.1).mul (hvm p.2)).stronglyMeasurable) hXm 1 zero_le_one
    (fun p ω => by
      unfold B
      simp only [norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hbi p.1 ω) (hbi p.2 ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) hXb
  have hsecond : ∀ᵐ ω ∂P, ∀ i j : Fin D.N,
      P[(fun z => Paper.spinSign (z.2 i)*Paper.spinSign (z.2 j))|past D q] ω =
      spinCovariance D q ω.1 i j + spinMean D q ω.1 i * spinMean D q ω.1 j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (native.spin.1 D hN hρ).2 q i j |>.2.2.2
  have hscore : ((score D V)^2) = (D.N:ℝ)⁻¹ • (fun ω => ∑ p, B p ω*X p ω) := by
    funext ω
    simpa only [B,X,score,fieldDot,Pi.pow_apply,Pi.smul_apply,smul_eq_mul] using
      normalized_square_expansion D (V ω) (fun i => Paper.spinSign (ω.2 i))
  have hscoreCond : P[(score D V)^2 | past D q] =ᵐ[P] fun ω =>
      (D.N:ℝ)⁻¹*(∑ p : Fin D.N × Fin D.N, B p ω *
        (spinCovariance D q ω.1 p.1 p.2 + spinMean D q ω.1 p.1 * spinMean D q ω.1 p.2)) := by
    rw [hscore]
    filter_upwards [condExp_smul (μ:=P) (D.N:ℝ)⁻¹ (fun ω => ∑ p, B p ω*X p ω) (past D q),
      hlin,hsecond] with ω hh hl h₂
    rw [hh,Pi.smul_apply,smul_eq_mul,hl]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [show P[X p|past D q] ω = _ from h₂ p.1 p.2]
  have hfirst : P[score D V|past D q] =ᵐ[P] fun ω => ⟪V ω,x D q ω⟫_ℝ := by
    filter_upwards [bridge hN hρ hV hB] with ω hω
    change score D V ω - P[score D V|past D q] ω = _ at hω
    rw [score_eq_inner,residual,inner_sub_right] at hω
    linarith only [hω]
  have hvar : condVar (past D q) (score D V) P =ᵐ[P] (fun ω => covarianceForm D q (V ω) ω) := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hq hS,hscoreCond,hfirst] with ω hh h₂ h₁
    change _ = P[(score D V)^2|past D q] ω - (P[score D V|past D q] ω)^2 at hh
    rw [hh,h₂,h₁]
    have hmean : ⟪V ω,x D q ω⟫_ℝ = (∑ i, V ω i*spinMean D q ω.1 i) / Real.sqrt (D.N:ℝ) := by
      change ⟪V ω,(Real.sqrt (D.N:ℝ))⁻¹ • spinMean D q ω.1⟫_ℝ = _
      rw [real_inner_smul_right,div_eq_inv_mul]
      congr 1
      simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
    rw [hmean,normalized_square_expansion,← mul_sub]
    unfold covarianceForm B
    rw [div_eq_inv_mul,Fintype.sum_prod_type,Fintype.sum_prod_type,←Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine (condExp_congr_ae ?_).symm.trans hvar
  filter_upwards [bridge hN hρ hV hB] with ω hw
  change (score D V ω-P[score D V|past D q] ω)^2 = _
  rw [show score D V ω-P[score D V|past D q] ω = ⟪V ω,residual D q ω⟫_ℝ from hw]

end
end SKSharp.Path
