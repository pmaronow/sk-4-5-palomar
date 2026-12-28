module
public import LowerWindowLagBudget
public import LowerWindowBL
public import LowerWindowScoreMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

def smallTailBudget (D : Trial) (d : ℝ) (j k : ℕ) : ℝ :=
  16^(k+2)*(clockMass D.N D.β D.ρ*(2*dyadicLag d j))

def roughDirectionBudget (D : Trial) (d h κ C A R : ℝ) (m k j : ℕ) : ℝ :=
  ((j:ℝ)+2)^(k+1)*(3^(k+2)*directionalBudget D d h κ C A R m k +
    (3*(j:ℝ))^(k+2)*(j:ℝ)*directionalBudget D d h κ C A R m k +
      3^(k+2)*smallTailBudget D d j k)

def roughScoreBudget (D : Trial) (d h κ C K A R : ℝ) (m k j : ℕ) : ℝ :=
  2^(2*(k+2))*((4*K*(1+((k:ℝ)+2)^2))^(k+2)+2^(2*(k+2)))*
    roughDirectionBudget D d h κ C A R m k j

theorem average_tailDirection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h : ℝ} (hd : 0 < d)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (S : Level → Field D.N → Point D → ℝ)
    (hS : ∀ q v ω, S q v ω ∈ Icc 0 (4*‖v‖^2)) (j k : ℕ) :
    (∫ ω, (∫ q, S q (lastDirection D d j q ω) ω ∂(π : Measure Level))^(k+2) ∂law D) ≤
      smallTailBudget D d j k := by
  let Q : Measure Level := π
  let P := law D
  let F (q : Level) (ω : Point D) := S q (lastDirection D d j q ω) ω
  let G (q : Level) (ω : Point D) := ‖lastDirection D d j q ω‖^2
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hg : Measurable (Function.uncurry G) := (lastDirection_joint D d j).norm.pow_const 2
  have hGb (q : Level) (ω : Point D) : G q ω ∈ Icc 0 4 := by
    have ht : ‖lastDirection D d j q ω‖ ≤ 2 := (norm_sub_le _ _).trans
      ((add_le_add (meanNorm D q ω) (realPath_norm D _ _)).trans_eq (by norm_num))
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by norm_num)⟩
  have hF (ω : Point D) : 0 ≤ ∫ q, F q ω ∂Q :=
    integral_nonneg fun q => (hS q _ ω).1
  have hG (ω : Point D) : (∫ q, G q ω ∂Q) ∈ Icc 0 4 := by
    have hb : (∫ q, G q ω ∂Q) ≤ ∫ _ : Level, (4:ℝ) ∂Q := integral_mono_of_nonneg
      (.of_forall fun q => (hGb q ω).1) (integrable_const _) (.of_forall fun q => (hGb q ω).2)
    exact ⟨integral_nonneg fun q => (hGb q ω).1,by simpa using hb⟩
  have hGm : Measurable (fun ω => ∫ q, G q ω ∂Q) := hg.stronglyMeasurable.integral_prod_left'.measurable
  have hI : Integrable (fun ω => (∫ q, G q ω ∂Q)^(k+2)) P :=
    Integrable.of_bound (hGm.pow_const _).aestronglyMeasurable (4^(k+2))
      (.of_forall fun ω => (Real.norm_of_nonneg (pow_nonneg (hG ω).1 _)).trans_le
        (pow_le_pow_left₀ (hG ω).1 (hG ω).2 _))
  have hFG (ω : Point D) : (∫ q, F q ω ∂Q) ≤ 4*(∫ q, G q ω ∂Q) := by
    have hq : Measurable (fun q : Level => (q,ω)) := measurable_id.prodMk measurable_const
    have hgm : Measurable (fun q : Level => G q ω) := by
      simpa only [Function.comp_def,Function.uncurry] using hg.comp hq
    have hId : Integrable (fun q => 4*G q ω) Q :=
      Integrable.of_bound (hgm.const_mul 4).aestronglyMeasurable (4*4) (.of_forall fun q => by
          change ‖4*G q ω‖ ≤ _
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (hGb q ω).1)]
          exact mul_le_mul_of_nonneg_left (hGb q ω).2 (by norm_num))
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun q => (hS q _ ω).1) hId
      (.of_forall fun q => (hS q _ ω).2)
  have hLag := average_terminalLagSquare D hN hρ π (dyadicLag_pos hd j).le
    (show 2*dyadicLag d j ≤ d by linarith only [dyadicLag_le hd.le j,hd])
    hπ (k+1)
  calc
    _ ≤ ∫ ω, (4*(∫ q, G q ω ∂Q))^(k+2) ∂P :=
      integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hF ω) _)
        (by simpa only [mul_pow] using hI.const_mul ((4:ℝ)^(k+2)))
        (.of_forall fun ω => pow_le_pow_left₀ (hF ω) (hFG ω) _)
    _ ≤ _ := by
      simp_rw [mul_pow,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hLag (by positivity : 0 ≤ (4:ℝ)^(k+2))).trans ?_
      have hm := clockMass_pos D hρ
      have hD := dyadicLag_pos hd j
      unfold smallTailBudget
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by
          rw [show (16:ℝ) = 4*4 by norm_num,mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : k+1 ≤ k+2)) (by positivity))
        (by positivity)

theorem rough_directional_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h κ C A R : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (hπm : ((π : Measure Level).map (Subtype.val : Level → ℝ)) ≤
      ENNReal.ofReal C • volume.restrict (Ioc d (d+h)))
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t) (m k j : ℕ) (hm : 0 < m)
    (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^(k+2) ∂law D) ≤ A) :
    let Q : Measure Level := π
    (∫ ω, (∫ q, directionalSquare D q (x D q ω) ω ∂Q)^(k+2) ∂law D) ≤
      roughDirectionBudget D d h κ C A R m k j ∧
    (∫ ω, (∫ q, conditionalDirectionalSquare D q (x D q ω) ω ∂Q)^(k+2) ∂law D) ≤
      roughDirectionBudget D d h κ C A R m k j := by
  let A' := directionalBudget D d h κ C A R m k
  let B' := smallTailBudget D d j k
  have h0 := average_firstDirection D hN hρ π hd hh hhd hκ hC hR hπ hCDF m k hm hA
  have h1 (i : ℕ) := average_lagDirection D hN hρ π hd hh hκ
    (dyadicLag_pos hd i) ((dyadicLag_le hd.le i).trans (by linarith)) hC hR hπ hπm
    hCDF m k hm hA
  have h2 := average_tailDirection D hN hρ π hd hπ (directionalSquare D)
    (directionalSquare_bounds D) j k
  have h2' := average_tailDirection D hN hρ π hd hπ (conditionalDirectionalSquare D)
    (conditionalDirectionalSquare_bounds D) j k
  constructor
  · exact window_dyadic_bound (D:=D) π d j (k+1) (directionalSquare D)
      (directionalSquare_joint D) (directionalSquare_bounds D)
      (.of_forall fun q => .of_forall fun ω => dyadicDirectionalSquare D d j q ω)
      (C₀:=A') (C₁:=A') (C₂:=B') h0.1 (fun i _ => (h1 i).1) h2
  · exact window_dyadic_bound (D:=D) π d j (k+1) (conditionalDirectionalSquare D)
      (conditionalDirectionalSquare_joint D hρ) (conditionalDirectionalSquare_bounds D)
      (.of_forall fun q => dyadicConditionalSquare D hN hρ hd j q)
      (C₀:=A') (C₁:=A') (C₂:=B') h0.2 (fun i _ => (h1 i).2) h2'

theorem rough_window_score (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {d h κ C K A R : ℝ} (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R)
    (hMass : 0 < LowerDensity.tentMass (freeMeasure D) d h)
    (hκb : ∀ q, LowerDensity.tentWeight (freeMeasure D) d h q ≤ K)
    (hπm : (LowerDensity.windowLaw (freeMeasure D) d h).map (Subtype.val : Level → ℝ) ≤
      ENNReal.ofReal C • volume.restrict (Ioc d (d+h)))
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t) (m k j : ℕ) (hm : 0 < m)
    (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^(k+2) ∂law D) ≤ A) :
    (∫ ω : Point D, |windowScore D (LowerDensity.windowLaw (freeMeasure D) d h) ω|^(2*(k+2))
      ∂law D) ≤ roughScoreBudget D d h κ C K A R m k j := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let π := LowerDensity.windowProb (freeMeasure D) hh hMass
  have hSupp : ∀ᵐ q ∂(π : Measure Level), q ∈ (π : Measure Level).support := Measure.support_mem_ae
  have hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h) :=
    hSupp.mono fun _ hq => LowerDensity.windowLaw_support _ hq
  have hDir := rough_directional_moment D hN hρ π hd hh hhd hκ hC hR hπ hπm hCDF m k j hm hA
  have hB := windowSelf_moment hN hρ hh hK hMass hκb (k+1)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hDir.2 (by positivity))
  refine (windowScore_evenMoment D hN hρ π (k+2) hB' hDir.1).trans_eq ?_
  unfold roughScoreBudget
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (k:ℝ)+1+1 = (k:ℝ)+2 by ring, show k+1+1=k+2 by omega,← add_mul]
  ring

end
end SKSharp.Path
