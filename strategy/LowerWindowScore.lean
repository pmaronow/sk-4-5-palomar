module
public import LowerPathBasics
public import LowerWindowLaw
public import QuantitativeFollowup.VectorSelfOverlapMoments

@[expose] public section

open MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup Set
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

def xi (D : Trial) (q : Level) (ω : Point D) : ℝ := ⟪x D q ω,residual D q ω⟫_ℝ

theorem selfOverlap_eq_normSq (D : Trial) (q : Level) (ω : Point D) :
    selfOverlap D q (show Sample D from ω) = ‖x D q ω‖^2 := by
  let v := spinMean D q ω.1
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  change ‖v‖^2/(D.N:ℝ) = ‖(Real.sqrt (D.N:ℝ))⁻¹ • v‖^2
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,
    Real.sq_sqrt hn.le,div_eq_inv_mul]

theorem spinScore_eq (D : Trial) (q : Level) (ω : Point D) :
    spinScore D q (show Sample D from ω) = ⟪x D q ω,spin D ω⟫_ℝ - ‖x D q ω‖^2/2 := by
  let v := spinMean D q ω.1
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have he : ⟪v,spinVector ω.2⟫_ℝ = fieldDot v ω.2 := by
    simp only [fieldDot,spinVector,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  have hx : ⟪x D q ω,spin D ω⟫_ℝ = fieldDot v ω.2/(D.N:ℝ) := by
    change ⟪(Real.sqrt (D.N:ℝ))⁻¹ • v,(Real.sqrt (D.N:ℝ))⁻¹ • spinVector ω.2⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_smul_right,he,← mul_assoc,← sq,inv_pow,
      Real.sq_sqrt hn.le,div_eq_inv_mul]
  rw [hx,← selfOverlap_eq_normSq]
  change (fieldDot v ω.2-‖v‖^2/2)/(D.N:ℝ) = fieldDot v ω.2/(D.N:ℝ) - (‖v‖^2/(D.N:ℝ))/2
  ring

theorem spinScore_centered (D : Trial) (q : Level) (ω : Point D) :
    2*spinScore D q (show Sample D from ω)-expectedSelfOverlap D q =
      centeredSelf D q (show Sample D from ω)+2*xi D q ω := by
  rw [spinScore_eq,centeredSelf,selfOverlap_eq_normSq,xi,residual,inner_sub_right,real_inner_self_eq_norm_sq]
  ring

theorem xi_cont (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ω : Point D) :
    Continuous (fun q => xi D q ω) :=
  (xCont hN hρ ω).inner (continuous_const.sub (xCont hN hρ ω))

theorem xi_bound (D : Trial) (q : Level) (ω : Point D) : |xi D q ω| ≤ 2 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (meanNorm D q ω) (residualNorm D q ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 2))

theorem centeredSelf_cont (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ω : Point D) :
    Continuous (fun q => centeredSelf D q (show Sample D from ω)) := by
  have h := continuous_vectorMeanOverlap (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have ht := ((xCont hN hρ ω).norm.pow 2).sub h
  convert ht using 1
  funext q
  change selfOverlap D q (show Sample D from ω)-expectedSelfOverlap D q =
    ‖x D q ω‖^2-expectedSelfOverlap D q
  rw [selfOverlap_eq_normSq]

theorem centeredSelf_bound (D : Trial) (q : Level) (ω : Point D) :
    |centeredSelf D q (show Sample D from ω)| ≤ 1 := by
  have hg := vectorMeanOverlap_nonneg_le_one (n:=D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hg
  have hw : ‖x D q ω‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (meanNorm D q ω)
  rw [centeredSelf,selfOverlap_eq_normSq,abs_le]
  constructor <;> linarith only [hg.1,hg.2,hw,sq_nonneg ‖x D q ω‖]

theorem windowScore_eq_components (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : Measure Level) [IsFiniteMeasure π] (ω : Point D) :
    windowScore D π (show Sample D from ω) = windowSelf D π (show Sample D from ω) +
      2*(∫ q, xi D q ω ∂π) := by
  have hB : Integrable (fun q => centeredSelf D q (show Sample D from ω)) π :=
    Integrable.of_bound (centeredSelf_cont D hN hρ ω).aestronglyMeasurable 1
      (.of_forall fun q => by simpa only [Real.norm_eq_abs] using centeredSelf_bound D q ω)
  have hxi : Integrable (fun q => xi D q ω) π :=
    Integrable.of_bound (xi_cont D hN hρ ω).aestronglyMeasurable 2
      (.of_forall fun q => by simpa only [Real.norm_eq_abs] using xi_bound D q ω)
  unfold windowScore windowSelf
  simp_rw [spinScore_centered D _ ω]
  rw [integral_add hB (hxi.const_mul 2),integral_const_mul]

end
end SKSharp.Path
