module
public import UClippedFamily
import all UClippedPhysical
import all SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
import all SKUpper.W.K_5_4a_dfbadf24f21f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private clippedPhysicalVariance_bounds from UClippedPhysical
open private rvDiam_nonneg from SKUpper.W.K_5_4a_dfbadf24f21f.Main
open private shellIntervalHolder from SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice

theorem mean_measurable (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap (n:=D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable

theorem mean_bounds (D : Trial) (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n:=D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q

private theorem assignedSquare_integrable (D : Trial) (a : ℝ) (η : Measure Level) [IsFiniteMeasure η] :
    Integrable (fun q => (expectedSelfOverlap D q-a)^2) η := by
  refine Integrable.of_bound (((mean_measurable D).sub measurable_const).pow_const 2).aestronglyMeasurable
    ((1+|a|)^2) (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  have h : |expectedSelfOverlap D q-a| ≤ 1+|a| := (abs_sub _ _).trans (add_le_add_left
    (show |expectedSelfOverlap D q| ≤ 1 by rw [abs_of_nonneg (mean_bounds D q).1]; exact (mean_bounds D q).2) _)
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

set_option maxHeartbeats 1400000 in
theorem clippedAssignedPiece_price (D : Trial) (hD : MomentTrial D) (i : ℕ)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    (a : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) :
    let M := clockMass D.N D.β D.ρ*bandValue D.s i
    let m := η.real univ
    (∫ q, clippedPhysicalVarianceAt D T q ∂η) ≤
      (1024/M)*Real.log (1+m*T*M/512)+512*((δ/2)/M)^(2/3:ℝ)*m^(1/3:ℝ)+
        (16*T/δ^2)*(∫ q, (expectedSelfOverlap D q-a)^2 ∂η) := by
  intro M m
  let g := expectedSelfOverlap D
  let S := {q : Level | |g q-a| ≤ δ/4}
  let ν := η.restrict S
  let f := clippedPhysicalVarianceAt D T
  let e := fun q : Level => (g q-a)^2
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  let : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hS : MeasurableSet S := measurableSet_le ((mean_measurable D).sub_const a).abs measurable_const
  have hI : Integrable f η := Integrable.of_bound (clippedPhysicalVariance_measurable D T).aestronglyMeasurable T
    (.of_forall fun q => by
      rw [Real.norm_of_nonneg (clippedPhysicalVariance_bounds D T hT q).1]
      exact (clippedPhysicalVariance_bounds D T hT q).2.1)
  have hIE : Integrable e η := assignedSquare_integrable D a η
  have hν : ν ≤ η := Measure.restrict_le_self
  have hM : 0 < M := mul_pos
    (mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1))
    (Geometry.bandValue_pos D i)
  have hν₀ : 0 ≤ ν.real univ := measureReal_nonneg
  have hm : ν.real univ ≤ m :=
    ENNReal.toReal_mono (measure_ne_top η _) (hν univ)
  have hGood : (∫ q, f q ∂ν) ≤
      (1024/M)*Real.log (1+m*T*M/512)+512*((δ/2)/M)^(2/3:ℝ)*m^(1/3:ℝ) := by
    by_cases h0 : ν = 0
    · rw [h0,integral_zero_measure]
      exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg
        (le_add_of_nonneg_right (by positivity [measureReal_nonneg (μ:=η) (s:=univ)]))))
        (by positivity [measureReal_nonneg (μ:=η) (s:=univ)])
    let _ : (ae ν).NeBot := ae_neBot.mpr h0
    have hPos : 0 < ν.real univ := by
      rw [measureReal_def,ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr h0),measure_lt_top _ _⟩
    have hBand : ∀ᵐ q ∂ν, a-δ/4 ≤ g q ∧ g q ≤ a+δ/4 := by
      filter_upwards [ae_restrict_mem hS] with q hq
      change |g q-a| ≤ δ/4 at hq
      have h := abs_le.mp hq
      constructor <;> linarith only [h.1,h.2]
    have hLo : a-δ/4 ≤ essInf g ν := le_essInf_of_ae_le _ (hBand.mono fun q h => h.1)
      (isCoboundedUnder_ge_of_le (ae ν) (fun q => (mean_bounds D q).2))
    have hHi : essSup g ν ≤ a+δ/4 := essSup_le_of_ae_le _ (hBand.mono fun q h => h.2)
      (isCoboundedUnder_le_of_le (ae ν) (fun q => (mean_bounds D q).1))
    have hDiam : restrictedMeanDiameter D ν ≤ δ/2 := by
      unfold restrictedMeanDiameter; change essSup g ν - essInf g ν ≤ _
      linarith only [hLo,hHi]
    have hDiam₀ := rvDiam_nonneg D ν hPos
    have hLog : Real.log (1+ν.real univ*T*M/512) ≤ Real.log (1+m*T*M/512) := by
      apply Real.log_le_log (by positivity)
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hT) hM.le) (by norm_num))
    have hP := clippedPhysicalVariance_price D hD i ν (hν.trans hη) hT
    have hLogPaid := mul_le_mul_of_nonneg_left hLog (by positivity : 0 ≤ 1024/M)
    have hShape₀ : ((δ/2)/M)^(2/3:ℝ) ≥ (restrictedMeanDiameter D ν/M)^(2/3:ℝ) :=
      Real.rpow_le_rpow (div_nonneg hDiam₀ hM.le) (div_le_div_of_nonneg_right hDiam hM.le) (by norm_num)
    have hShape₁ : (ν.real univ)^(1/3:ℝ) ≤ m^(1/3:ℝ) := Real.rpow_le_rpow hν₀ hm (by norm_num)
    have hShape := mul_le_mul hShape₀ hShape₁ (Real.rpow_nonneg hν₀ (1/3:ℝ))
      (Real.rpow_nonneg (by positivity) (2/3:ℝ))
    have hShapePaid : 512*(restrictedMeanDiameter D ν/M)^(2/3:ℝ)*(ν.real univ)^(1/3:ℝ) ≤
        512*((δ/2)/M)^(2/3:ℝ)*m^(1/3:ℝ) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hShape (by norm_num : (0:ℝ)≤512)
    exact hP.trans (add_le_add hLogPaid hShapePaid)
  have hBad : (∫ q in Sᶜ, f q ∂η) ≤ (16*T/δ^2)*(∫ q, e q ∂η) := by
    calc
      _ ≤ ∫ q in Sᶜ, (16*T/δ^2)*e q ∂η := by
        refine integral_mono_ae hI.restrict (hIE.restrict.const_mul _) ?_
        filter_upwards [ae_restrict_mem hS.compl] with q hq
        have hδ' : δ/4 ≤ |g q-a| := le_of_lt (lt_of_not_ge hq)
        have hSq : δ^2/16 ≤ e q := by
          exact (show δ^2/16 = (δ/4)^2 by ring).le.trans
            ((pow_le_pow_left₀ (by positivity : 0 ≤ δ/4) hδ' 2).trans_eq (sq_abs _))
        refine (clippedPhysicalVariance_bounds D T hT q).2.1.trans ?_
        calc
          T = (16*T/δ^2)*(δ^2/16) := by field_simp [hδ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 16*T/δ^2)
      _ ≤ ∫ q, (16*T/δ^2)*e q ∂η :=
        integral_mono_measure Measure.restrict_le_self (.of_forall fun q => by unfold e; positivity) (hIE.const_mul _)
      _ = _ := integral_const_mul ..
  rw [← integral_add_compl hS hI]
  exact add_le_add hGood hBad

set_option maxHeartbeats 1200000 in
theorem clippedAssignedFamily_price (D : Trial) (hD : MomentTrial D) (i : ℕ)
    {n : ℕ} (η : Fin n → Measure Level)
    (hη : ∀ j, η j ≤ (freeMeasure D).restrict (cdfBand D i))
    (a : Fin n → ℝ) {δ T c : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hc : 0 < c) (hCount : (n:ℝ) ≤ c) :
    let M := clockMass D.N D.β D.ρ*bandValue D.s i
    let m := ∑ j, (η j).real univ
    (∑ j, ∫ q, clippedPhysicalVarianceAt D T q ∂η j) ≤
      (1024*c/M)*Real.log (1+m*T*M/(512*c))+
        512*(c*δ/(2*M))^(2/3:ℝ)*m^(1/3:ℝ)+
        (16*T/δ^2)*(∑ j, ∫ q, (expectedSelfOverlap D q-a j)^2 ∂η j) := by
  intro M m
  let μ := fun j => (η j).real univ
  let e := fun j => ∫ q, (expectedSelfOverlap D q-a j)^2 ∂η j
  let coef := T*M/512
  let ζ := (16*T/δ^2)
  have hM : 0 < M := mul_pos
    (mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1))
    (Geometry.bandValue_pos D i)
  have hμ (j : Fin n) : 0 ≤ μ j := measureReal_nonneg
  have hm : 0 ≤ m := Finset.sum_nonneg fun j _ => hμ j
  have hCoef : 0 ≤ coef := by unfold coef; positivity
  have hP (j : Fin n) : (∫ q, clippedPhysicalVarianceAt D T q ∂η j) ≤
      (1024/M)*Real.log (1+coef*μ j)+512*((δ/2)/M)^(2/3:ℝ)*(μ j)^(1/3:ℝ)+ζ*e j := by
    have hj := clippedAssignedPiece_price D hD i (hη j) (a j) hδ hT
    refine hj.trans_eq ?_
    have he : μ j*T*M/512 = coef*μ j := by unfold coef; ring
    change _ = _
    rw [← he]
  have hJ := sum_log_mass_le Finset.univ μ hCoef hc (by simpa using hCount) (fun j _ => hμ j)
  have hδM : 0 ≤ (δ/2)/M := by positivity
  have hH := shellIntervalHolder (fun _ : Fin n => (δ/2)/M) μ (fun _ => hδM) hμ
  have hH' : (∑ j, (((δ/2)/M)^(2/3:ℝ)*(μ j)^(1/3:ℝ))) ≤
      (c*δ/(2*M))^(2/3:ℝ)*m^(1/3:ℝ) := by
    refine hH.trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    have h := mul_le_mul_of_nonneg_right hCount hδM
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm _)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact h.trans_eq (by ring)
  calc
    _ ≤ ∑ j, ((1024/M)*Real.log (1+coef*μ j)+512*(((δ/2)/M)^(2/3:ℝ)*(μ j)^(1/3:ℝ))+ζ*e j) :=
      Finset.sum_le_sum fun j _ => (hP j).trans_eq (by ring)
    _ = (1024/M)*(∑ j, Real.log (1+coef*μ j))+
        512*(∑ j, (((δ/2)/M)^(2/3:ℝ)*(μ j)^(1/3:ℝ)))+ζ*(∑ j, e j) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ (1024/M)*(c*Real.log (1+coef*m/c))+512*(c*δ/(2*M))^(2/3:ℝ)*m^(1/3:ℝ)+ζ*(∑ j, e j) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ (by positivity))
        ((mul_le_mul_of_nonneg_left hH' (by norm_num : (0:ℝ)≤512)).trans_eq (by ring))) le_rfl
    _ = _ := by
      have he : coef*m/c = m*T*M/(512*c) := by unfold coef; ring
      rw [he]
      ring

end
end SKSharp.UpperFlank
