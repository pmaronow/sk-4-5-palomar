module
public import LowerWindowDecompose
public import LowerWindowScore

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal InnerProductSpace

namespace SKSharp.LowerTruncation
noncomputable section

theorem tail_le_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} {a : ℝ} (ha : 0 < a) (k : ℕ)
    (hi : Integrable (fun ω => |f ω|^k) P) :
    P.real {ω | a < |f ω|} ≤ (∫ ω, |f ω|^k ∂P)/a^k := by
  have hn : 0 < a^k := pow_pos ha _
  have hgi : Integrable (fun ω => |f ω|^k/a^k) P := hi.div_const _
  have h := hgi.measure_le_integral (.of_forall fun ω => div_nonneg
    (pow_nonneg (abs_nonneg _) _) hn.le) (s := {ω | a < |f ω|}) (fun ω hω => by
      change a < |f ω| at hω
      exact (le_div_iff₀ hn).mpr ((one_mul _).trans_le
        (pow_le_pow_left₀ ha.le hω.le _)))
  rw [integral_div] at h
  calc
    _ ≤ (ENNReal.ofReal ((∫ ω, |f ω|^k ∂P)/a^k)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = _ := ENNReal.toReal_ofReal
      (div_nonneg (integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _) hn.le)

end
end SKSharp.LowerTruncation

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem windowScore_measurable (D : Trial)
    (π : ProbabilityMeasure Level) :
    Measurable (fun ω : Point D => windowScore D (π : Measure Level) (show Sample D from ω)) := by
  have hraw : Measurable (fun ω : Point D => (show Sample D from ω)) :=
    fun _ hs => hs.nullMeasurableSet
  have hs : Measurable (spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N =>
      (Real.sqrt D.N)⁻¹ • spinVector σ)).comp (measurable_snd.comp hraw)
  have hf : Measurable (fun z : Level × Point D => ⟪x D z.1 z.2,spin D z.2⟫_ℝ) :=
    (x_joint D).inner (hs.comp measurable_snd)
  have hg : Measurable (fun z : Level × Point D => expectedSelfOverlap D z.1) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap (n:=D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst
  have hh : Measurable (fun z : Level × Point D =>
      2*(⟪x D z.1 z.2,spin D z.2⟫_ℝ-‖x D z.1 z.2‖^2/2)-expectedSelfOverlap D z.1) :=
    ((hf.sub (((x_joint D).norm.pow_const 2).div_const 2)).const_mul 2).sub hg
  have iH := hh.stronglyMeasurable.integral_prod_left' (μ := (π : Measure Level))
  have he (ω : Point D) : windowScore D (π : Measure Level) (show Sample D from ω) =
    ∫ q, 2*(⟪x D q ω,spin D ω⟫_ℝ-‖x D q ω‖^2/2)-expectedSelfOverlap D q ∂(π : Measure Level) := by
    unfold windowScore
    apply integral_congr_ae
    exact .of_forall fun q => by
      change 2*spinScore D q ω-expectedSelfOverlap D q = _
      rw [spinScore_eq D q ω]
  simp_rw [he]
  exact iH.measurable

theorem windowScore_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (ω : Point D) :
    |windowScore D (π : Measure Level) (show Sample D from ω)| ≤ 5 := by
  rw [windowScore_eq_components D hN hρ]
  let Q : Measure Level := π
  have hB : |windowSelf D Q (show Sample D from ω)| ≤ 1 := by
    unfold windowSelf
    change ‖∫ q, centeredSelf D q (show Sample D from ω) ∂Q‖ ≤ 1
    refine (norm_integral_le_integral_norm (μ:=Q) (fun q : Level => centeredSelf D q (show Sample D from ω))).trans ?_
    have hi : (∫ q : Level, ‖centeredSelf D q (show Sample D from ω)‖ ∂Q) ≤
        ∫ _ : Level, (1:ℝ) ∂Q := integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) (integrable_const _)
      (.of_forall fun q => centeredSelf_bound D q ω)
    simpa using hi
  have hξ : |∫ q, xi D q ω ∂Q| ≤ 2 := by
    change ‖∫ q, xi D q ω ∂Q‖ ≤ 2
    refine (norm_integral_le_integral_norm (μ:=Q) (fun q : Level => xi D q ω)).trans ?_
    have hi : (∫ q : Level, ‖xi D q ω‖ ∂Q) ≤ ∫ _ : Level, (2:ℝ) ∂Q :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
        (.of_forall fun q => xi_bound D q ω)
    simpa using hi
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hB,hξ]

theorem windowScore_projection_tail (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q : Level) {a A : ℝ} (ha : 0 < a) (k : ℕ)
    (hk : 0 < k)
    (hA : (∫ ω : Point D, |windowScore D (π : Measure Level) (show Sample D from ω)|^k
      ∂law D) ≤ A) :
    (law D).real {ω | a < |physicalProjection D q (windowScore D (π : Measure Level))
      (show Sample D from ω)|} ≤ A/a^k := by
  let Q : Measure Level := π
  let P : Measure (Point D) := law D
  let S (ω : Point D) := windowScore D Q (show Sample D from ω)
  let T (ω : Point D) := physicalProjection D q (windowScore D Q) (show Sample D from ω)
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hS : Measurable S := windowScore_measurable D π
  have hSi : Integrable (fun ω => |S ω|^k) P := Integrable.of_bound
    (hS.abs.pow_const _).aestronglyMeasurable (5^k) (.of_forall fun ω =>
      (Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (windowScore_bound D hN hρ π ω) _))
  have hJ := integral_norm_condExp_rpow_le (μ:=P) (m:=past D q) (p:=(k:ℝ)) (f:=S)
    (by exact_mod_cast hk) (by simpa only [Real.rpow_natCast,Real.norm_eq_abs] using hSi)
  have hTM : Measurable T :=
    (stronglyMeasurable_condExp (μ:=P) (m:=past D q) (f:=S)).measurable.mono (pastLe hN hρ q) le_rfl
  have hNrm : ∀ᵐ ω ∂P, |T ω| ≤ 5 := by
    have hF : (fun ω => ‖S ω‖) ≤ᵐ[P] (fun _ => (5:ℝ)) :=
      .of_forall fun ω => windowScore_bound D hN hρ π ω
    have hF' : Integrable (fun ω => ‖S ω‖) P := Integrable.of_bound
      hS.norm.aestronglyMeasurable 5
      (.of_forall fun ω => (Real.norm_of_nonneg (norm_nonneg _)).trans_le
        (windowScore_bound D hN hρ π ω))
    have hcf := condExp_mono (m := past D q) hF' (integrable_const (5:ℝ)) hF
    rw [condExp_const (pastLe hN hρ q)] at hcf
    exact (norm_condExp_le (μ:=P) (m:=past D q) S).trans hcf
  have hTi : Integrable (fun ω => |T ω|^k) P := Integrable.of_bound
    (hTM.abs.pow_const _).aestronglyMeasurable (5^k) (hNrm.mono fun ω hω =>
      (Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) hω _))
  have hT : (∫ ω, |T ω|^k ∂P) ≤ A := by
    have h1 : (∫ ω, |T ω|^k ∂P) ≤ ∫ ω, |S ω|^k ∂P := by
      change (∫ ω, |P[S | past D q] ω|^k ∂P) ≤ ∫ ω, |S ω|^k ∂P
      simpa only [Real.rpow_natCast,Real.norm_eq_abs] using hJ
    exact h1.trans hA
  exact (LowerTruncation.tail_le_moment ha k hTi).trans (div_le_div_of_nonneg_right hT (pow_nonneg ha.le _))

end
end SKSharp.Path
