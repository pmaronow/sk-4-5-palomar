module
public import LowerWindowCenter
public import LowerWindowDecompose

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem windowSelf_moment {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hm : 0 < LowerDensity.tentMass (freeMeasure D) a h)
    (hκb : ∀ q, LowerDensity.tentWeight (freeMeasure D) a h q ≤ K) (j : ℕ) :
    let π := LowerDensity.windowLaw (freeMeasure D) a h
    (∫ ω : Point D, (windowSelf D π (show Sample D from ω)^2)^(j+1) ∂law D) ≤
      (4*K*(1+((j:ℝ)+1)^2))^(j+1)*
        (∫ ω, (∫ q, conditionalDirectionalSquare D q (x D q ω) ω ∂π)^(j+1) ∂law D) := by
  let κ := LowerDensity.tentWeight (freeMeasure D) a h
  let π := LowerDensity.windowLaw (freeMeasure D) a h
  let J (q : Level) (ω : Point D) := conditionalDirectionalSquare D q (x D q ω) ω
  let w (ω : Point D) := ∫ q, J q ω ∂π
  let G (ω : Sample D) := 4 * ∫ q, κ q^2*
    LowerMeanSquare.measureBudget D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1 ∂freeMeasure D
  have hK' (q : Level) : κ q ∈ Icc 0 K :=
    ⟨div_nonneg (LowerDensity.tent_nonneg _ _ _) hm.le,hκb q⟩
  have hκ : Continuous κ := LowerDensity.tentWeight_cont _ _ _
  have hρ' : oldTime D < 1 := by unfold oldTime; linarith
  have hβ := D.positiveBeta.ne'
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hFree : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hπ : IsProbabilityMeasure π := LowerDensity.windowLaw_probability _ hh hm
  have hJ (q : Level) (ω : Point D) : J q ω ∈ Icc 0 4 := by
    have h := conditionalDirectionalSquare_bounds D q (x D q ω) ω
    exact ⟨h.1,h.2.trans (by nlinarith only [pow_le_one₀ (norm_nonneg (x D q ω)) (meanNorm D q ω) (n:=2)])⟩
  have hXc : Measurable (fun z : Level × Point D => (z.1,(x D z.1 z.2,z.2))) :=
    measurable_fst.prodMk ((x_joint D).prodMk measurable_snd)
  have hJm : Measurable (Function.uncurry J) := by
    change Measurable (fun z : Level × Point D => conditionalDirectionalSquare D z.1 (x D z.1 z.2) z.2)
    simpa only [Function.comp_def] using (conditionalDirectionalSquare_joint D hρ).comp hXc
  have hGm : Measurable (fun z : Level × Sample D =>
      LowerMeanSquare.measureBudget D.profile.val D.β (oldTime D) (oldTimeBound D) z.1 z.2.1) :=
    by
      have hp : Measurable (fun z : Level × Sample D => (z.1,z.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      simpa only [Function.comp_def,Function.uncurry] using
        (LowerMeanSquare.measurable_measureBudget (n:=D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D)).comp hp
  have hcast : Measurable (fun ω : Point D => (show Sample D from ω)) := fun _ h => h.nullMeasurableSet
  have hT : Measurable (fun z : Level × Point D => (z.1,(show Sample D from z.2))) :=
    measurable_fst.prodMk (hcast.comp measurable_snd)
  let Q := freeMeasure D
  let P := law D
  let b (q : Level) (ω : Point D) :=
    LowerMeanSquare.measureBudget D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1
  have hbm : Measurable (Function.uncurry b) := by
    change Measurable (fun z : Level × Point D =>
      LowerMeanSquare.measureBudget D.profile.val D.β (oldTime D) (oldTimeBound D) z.1 z.2.1)
    simpa only [Function.comp_def] using hGm.comp hT
  let E : Set (Level × Point D) := {z | b z.1 z.2 ≤ J z.1 z.2}
  have hmE : MeasurableSet E := measurableSet_le hbm hJm
  have hlevel : ∀ᵐ (q : Level) ∂Q, ∀ᵐ (ω : Point D) ∂P, (q,ω) ∈ E := by
    filter_upwards with q
    have hv := meanSquareBudget_le_covarianceForm D hN hρ
    have hw := conditionalDirectionalSquare_covariance (D:=D) (q:=q) hN hρ
      (x_past D hN hρ (le_rfl : q ≤ q)) (meanNorm D q)
    filter_upwards [hv,hw] with ω h₁ h₂
    exact (h₁ q).trans_eq h₂.symm
  have hrow : ∀ᵐ (ω : Point D) ∂P, G ω ≤ 4*K*w ω := by
    have he := (Measure.ae_ae_comm hmE).mp hlevel
    filter_upwards [he] with ω hω
    have hRowMap : Measurable (fun q : Level => (q,ω)) := measurable_id.prodMk measurable_const
    have hi : Measurable (fun q => J q ω) := by
      simpa only [Function.comp_def,Function.uncurry] using hJm.comp hRowMap
    have hji : Integrable (fun q => κ q*J q ω) Q := by
      refine Integrable.of_bound (hκ.measurable.mul hi).aestronglyMeasurable (K*4)
        (.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK' q).1 (hJ q ω).1)]
      exact mul_le_mul (hK' q).2 (hJ q ω).2 (hJ q ω).1 hK
    have h := integral_mono_of_nonneg
      (f := fun q => κ q^2*b q ω) (g := fun q => K*(κ q*J q ω))
      (.of_forall fun q => mul_nonneg (sq_nonneg (κ q))
        (LowerMeanSquare.measureBudget_nonneg _ _ _ _ q ω.1))
      (hji.const_mul K) (by
        filter_upwards [hω] with q hq
        change b q ω ≤ J q ω at hq
        change κ q^2*b q ω ≤ K*(κ q*J q ω)
        calc
          _ ≤ κ q^2*J q ω := mul_le_mul_of_nonneg_left hq (sq_nonneg (κ q))
          _ = κ q*(κ q*J q ω) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hK' q).2 (mul_nonneg (hK' q).1 (hJ q ω).1))
    unfold G w π
    rw [LowerDensity.windowLaw_integral]
    rw [integral_const_mul] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have hGi : Measurable G :=
    (measurable_const (a := (4:ℝ))).mul
      ((((hκ.measurable.comp measurable_fst).pow_const 2).mul hGm).stronglyMeasurable.integral_prod_left').measurable
  have hBs : Measurable (fun ω : Sample D => windowSelf D π ω) := by
    have hc : Measurable (fun z : Level × Sample D => (z.1,z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hs : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
      simpa only [Function.comp_def,Function.uncurry,selfOverlap,vectorSelfOverlap,LowerMeanSquare.measureScore] using
        (LowerMeanSquare.measurable_measureScore (n:=D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D)).comp hc
    have ht : Measurable (fun z : Level × Sample D => expectedSelfOverlap D z.1) :=
      ((continuous_vectorMeanOverlap (n:=D.N) D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)).measurable.comp measurable_fst)
    exact (hs.sub ht).stronglyMeasurable.integral_prod_left'.measurable
  have hb := LowerMeanSquare.measureMeanSquare_moment D.positiveSize D.profile.val D.β
    (oldTime D) D.s hβ hρ' (floorBound D) D.profile.property κ hκ j
  let S (ω : Sample D) := ∫ q, κ q*selfOverlap D q ω ∂freeMeasure D
  change (∫ ω : Sample D, ((S ω-(∫ v, S v ∂physicalLaw D))^2)^(j+1) ∂physicalLaw D) ≤
    (1+((j:ℝ)+1)^2)^(j+1)*(∫ ω : Sample D, G ω^(j+1) ∂physicalLaw D) at hb
  have hS (ω : Sample D) :
      S ω-(∫ v, S v ∂physicalLaw D) = windowSelf D π ω := (windowSelf_center D hh hm ω).symm
  simp_rw [hS] at hb
  have hb' : (∫ ω : Point D, (windowSelf D π ω^2)^(j+1) ∂P) ≤
      (1+((j:ℝ)+1)^2)^(j+1)*(∫ ω : Point D, G ω^(j+1) ∂P) := by
    calc
      _ = ∫ ω : Sample D, (windowSelf D π ω^2)^(j+1) ∂physicalLaw D :=
        completedIntegral D (f:=fun ω => (windowSelf D π ω^2)^(j+1)) ((hBs.pow_const 2).pow_const (j+1))
      _ ≤ _ := hb.trans_eq (congrArg (fun z : ℝ => (1+((j:ℝ)+1)^2)^(j+1)*z)
        (completedIntegral D (f:=fun ω => G ω^(j+1)) (hGi.pow_const (j+1))).symm)
  have hGiBound : ∫ ω, (G (show Sample D from ω))^(j+1) ∂law D ≤
      (4*K)^(j+1)*∫ ω, w ω^(j+1) ∂law D := by
    rw [← integral_const_mul]
    have hw : Measurable w := hJm.stronglyMeasurable.integral_prod_left'.measurable
    have hwb (ω : Point D) : w ω ∈ Icc 0 4 := by
      refine ⟨integral_nonneg fun q => (hJ q ω).1,?_⟩
      have hm : (∫ q, J q ω ∂π) ≤ ∫ _ : Level, (4:ℝ) ∂π :=
        integral_mono_of_nonneg (.of_forall fun q => (hJ q ω).1) (integrable_const _)
          (.of_forall fun q => (hJ q ω).2)
      simpa only [integral_const,probReal_univ,one_smul] using hm
    have hwi : Integrable (fun ω => w ω^(j+1)) (law D) := Integrable.of_bound
      (hw.pow_const _).aestronglyMeasurable (4^(j+1)) (.of_forall fun ω =>
        (Real.norm_of_nonneg (pow_nonneg (hwb ω).1 _)).trans_le
          (pow_le_pow_left₀ (hwb ω).1 (hwb ω).2 _))
    have h0 (ω : Point D) : 0 ≤ G ω := mul_nonneg (by norm_num)
      (integral_nonneg fun q => mul_nonneg (sq_nonneg (κ q))
        (LowerMeanSquare.measureBudget_nonneg D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1))
    refine integral_mono_of_nonneg (f:=fun (ω : Point D) => (G ω)^(j+1))
      (g:=fun ω => (4*K)^(j+1)*w ω^(j+1))
      (.of_forall fun ω => pow_nonneg (h0 ω) _) (hwi.const_mul _) ?_
    filter_upwards [hrow] with ω hω
    exact (pow_le_pow_left₀ (h0 ω) hω _).trans_eq (mul_pow ..)
  exact hb'.trans ((mul_le_mul_of_nonneg_left hGiBound (by positivity)).trans_eq (by
    rw [← mul_assoc,← mul_pow,mul_comm (1+((j:ℝ)+1)^2)]))

end
end SKSharp.Path
