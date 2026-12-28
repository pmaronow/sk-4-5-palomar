module
public import MovingResidual

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency true

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]

theorem fluctuation_bound (D : Trial) (q : Level) (ω : Point D) : |fluctuation D q ω|≤1 := by
  unfold fluctuation centeredSelf
  obtain ⟨hg₀,hg₁⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hS : selfOverlap D q ω∈Icc (0:ℝ) 1 := by
    rw [selfOverlap_eq_normSq]
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) (meanNorm D q ω) 2).trans_eq (one_pow _)⟩
  obtain ⟨h₀,h₁⟩ := hS
  change 0≤expectedSelfOverlap D q at hg₀
  change expectedSelfOverlap D q≤1 at hg₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fluctuation_average_bounded (hN : 2≤D.N) (ht : 0<D.ρ) (ν : Measure Level) [IsFiniteMeasure ν] :
    MemLp (fun ω => ∫ q, fluctuation D q ω ∂ν) ⊤ (law D) := by
  have hM : Measurable (Function.uncurry (fluctuation D)) := fluctuation_meas hN ht
  exact Delay.average_bounded (joint_bound (χ := ν) measurable_id hM (fluctuation_bound D))

theorem longitudinal_nonneg (D : Trial) (q : Level) : 0≤longitudinal D q :=
  integral_nonneg fun _ => sq_nonneg _

theorem fluctuation_signed_square (hN : 2≤D.N) (ht : 0<D.ρ) (hν : ν≤freeMeasure D)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0≤K) (hF : ∀ z,|f z|≤K) :
    (∫ ω, (∫ q, f q*fluctuation D q ω ∂ν)^2 ∂law D) ≤
      4*K^2*(16*(∫ q, meanEnergy D q ∂ν)+8*(∫ q, longitudinal D q ∂ν)) := by
  rcases hK.eq_or_lt with hZ|hK
  · have hf' : f=0 := funext fun z => abs_eq_zero.mp (le_antisymm (by simpa only [← hZ] using hF z) (abs_nonneg _))
    simp [hf',← hZ]
  let g (u : Bool) (q : Level) := ENNReal.ofReal ((if u then f q else -f q)/K)
  let μ (u : Bool) := ν.withDensity (g u)
  have hG (u : Bool) : Measurable (g u) := by
    cases u
    · exact (hf.neg.div_const K).ennreal_ofReal
    · exact (hf.div_const K).ennreal_ofReal
  have hg (u : Bool) (q : Level) : g u q≤1 := by
    have hcomp : (if u then f q else -f q)≤K := by
      cases u
      · exact (neg_le_abs (f q)).trans (hF q)
      · exact (le_abs_self (f q)).trans (hF q)
    exact ENNReal.ofReal_le_one.mpr ((div_le_one hK).2 hcomp)
  have hμ (u : Bool) : μ u≤ν := by
    exact (withDensity_mono (.of_forall (hg u))).trans_eq withDensity_one
  let _ (u : Bool) : IsFiniteMeasure (μ u) := isFiniteMeasure_of_le ν (hμ u)
  let X (u : Bool) (ω : Point D) := ∫ q, fluctuation D q ω ∂μ u
  have hS (u : Bool) : (∫ ω, (X u ω)^2 ∂law D)≤
      16*(∫ q, meanEnergy D q ∂ν)+8*(∫ q, longitudinal D q ∂ν) := by
    apply (fluctuation_square hN ht ((hμ u).trans hν)).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (integral_mono_measure (hμ u) (.of_forall (energy_nonneg D)) (energy_integrable D ν)) (by norm_num))
      (mul_le_mul_of_nonneg_left (integral_mono_measure (hμ u) (.of_forall (longitudinal_nonneg D)) (long_int hN ht)) (by norm_num))
  have hI (u : Bool) : Integrable (fun ω => (X u ω)^2) (law D) :=
    (Power.boundedPow (fluctuation_average_bounded hN ht (μ u)) 2).integrable le_top
  have hE (ω : Point D) : (∫ q,f q*fluctuation D q ω ∂ν)=K*(X true ω-X false ω) := by
    have hfl : Measurable (fun q => fluctuation D q ω) := (centeredSelf_cont D hN ht ω).measurable
    have hm (u : Bool) : Measurable (fun q => (g u q).toReal*fluctuation D q ω) :=
      (hG u).ennreal_toReal.mul hfl
    have hi (u : Bool) : Integrable (fun q => (g u q).toReal*fluctuation D q ω) ν := by
      refine Integrable.of_bound (hm u).aestronglyMeasurable 1 (.of_forall fun q => ?_)
      rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs,←one_mul (1:ℝ)]
      exact mul_le_mul ((ENNReal.toReal_mono (by norm_num) (hg u q)).trans_eq ENNReal.toReal_one)
        (fluctuation_bound D q ω) (abs_nonneg _) zero_le_one
    unfold X μ
    rw [integral_withDensity_eq_integral_toReal_smul (hG true) (.of_forall fun q => (hg true q).trans_lt ENNReal.one_lt_top),
      integral_withDensity_eq_integral_toReal_smul (hG false) (.of_forall fun q => (hg false q).trans_lt ENNReal.one_lt_top)]
    simp only [smul_eq_mul]
    rw [← integral_sub (hi true) (hi false),← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun q => by
      simp only [g,ite_true,Bool.false_eq_true,ite_false,ENNReal.toReal_ofReal']
      by_cases h0 : 0≤f q
      · have h1 : -f q/K≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) hK.le
        rw [max_eq_left (div_nonneg h0 hK.le),max_eq_right h1]
        field_simp
        ring
      · have h₀ : f q≤0 := le_of_lt (lt_of_not_ge h0)
        rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h₀ hK.le),max_eq_left (div_nonneg (neg_nonneg.mpr h₀) hK.le)]
        field_simp
        ring
  simp_rw [hE,mul_pow,integral_const_mul]
  rw [mul_comm (4:ℝ) (K^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  calc
    (∫ ω, (X true ω-X false ω)^2 ∂law D) ≤ ∫ ω, 2*((X true ω)^2+(X false ω)^2) ∂law D := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (((hI true).add (hI false)).const_mul 2) ?_
      exact .of_forall fun ω => by linarith only [sq_nonneg (X true ω+X false ω)]
    _ = 2*((∫ ω, (X true ω)^2 ∂law D)+(∫ ω, (X false ω)^2 ∂law D)) := by
      rw [integral_const_mul,integral_add (hI true) (hI false)]
    _ ≤ 4*(16*(∫ q, meanEnergy D q ∂ν)+8*(∫ q, longitudinal D q ∂ν)) := by linarith only [hS true,hS false]

end
end SKSharp.Moving
