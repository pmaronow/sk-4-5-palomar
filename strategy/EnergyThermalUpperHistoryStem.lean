module
public import EnergyStemBudget
public import EnergySecularUpper
public import EnergyThermalSignedMoments
public import UWindowPrices

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open SKSharp.Heat.Sites SKSharp.Path SKSharp.UpperFlank
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem earlierWindow_mass_of_cdf (D : Trial) {top C Δ : ℝ} (F : CDFControls D top C Δ)
    (hAtom : ∀ p, freeMeasure D {p}=0) (p : Level) (hp : (p:ℝ)+2*Δ ≤ top)
    {h a : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hΔ : Δ ≤ h) :
    (freeMeasure D).real (earlierShell p a h) ≤ (3*C)*h := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hFin : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hI (q : Level) (hq : q ≤ p) : ν.real (Ioc q p) ≤ C*((p:ℝ)-(q:ℝ)+Δ) := by
    change (parisiFreeMeasure D.profile.val D.s).real (Ioc q p) ≤ _
    rw [nativeStreaming_free_real_Ioc D.profile.val D.s hFin D.profile.property q p hq]
    exact F.increment _ _ q.property.1 hq hp
  have hP : ν.real (Iic p) ≤ C*((p:ℝ)+Δ) := by
    have hp₀ : (0:Level) ≤ p := p.property.1
    have he : ν.real (Iic p) = ν.real (Ioc 0 p) := by
      apply measureReal_congr
      have hNo : ∀ᵐ z ∂ν, z ≠ 0 := ae_iff.mpr (by
        rw [show {z : Level | ¬ z ≠ 0} = {0} by ext z; simp]
        exact hAtom 0)
      filter_upwards [hNo] with z hz
      have hz₀ : 0 < z := lt_of_le_of_ne z.property.1 (Ne.symm hz)
      simp only [mem_Iic,mem_Ioc,hz₀,true_and]
    rw [he]
    simpa only [show ((0:Level):ℝ)=0 from rfl,sub_zero] using hI 0 hp₀
  exact earlierWindow_mass_of_intervals ν p ha hΔ hh (zero_le_one.trans F.constant) hI hP

theorem upperStemBudget_of_cdf {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (D : Trial) (_hD : MomentTrial D) {top C Δ : ℝ} (_F : CDFControls D top C Δ)
      (_hβD : D.β=β) (_hAtom : ∀ p, freeMeasure D {p}=0)
      (p q : Level) (_hp : (p:ℝ)+2*Δ ≤ top) (w : ℝ) (j : ℕ) {k : ℕ} (_hk : 1 ≤ k)
      {η v P R L : ℝ}, 0 < η → Δ ≤ η → η ≤ (p:ℝ)/2 →
      0 < v → v ≤ cdf D ((p:ℝ)/2) → 0 ≤ P → 0 < L →
      replicaMoment D q w (2*j) ≤ P → replicaMoment D q w (k*j) ≤ R →
      let M := clockMass D.N D.β D.ρ
      StemBudget D p q w j
        (√(weightedJ D p q w j) *
          ((3*C)*η*√(L*(B*logSize D.N^2/(M*v^2))+4*(R/L^(k-1)))+
          (2*(3*C))*√(4320*√P/(M*v^2)))) := by
  obtain ⟨B,hB,hTherm⟩ := native.thermal.2 β (zero_lt_one.trans hβ)
  refine ⟨B,hB,?_⟩
  intro D hD top C Δ F hβD hAtom p q hp w j k hk η v P R L hη hΔ hηp hv hCDF hP hL hP₂ hR
  dsimp only
  let M := clockMass D.N D.β D.ρ
  have hN := hD.1
  have ht := hD.2.2.1
  have hM := clockMass_pos D ht
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hMass {h a : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hΔh : Δ ≤ h) : ν.real (earlierShell p a h) ≤ (3*C)*h :=
    earlierWindow_mass_of_cdf D F hAtom p hp ha hh hΔh
  have hJ₀ : ∀ᵐ z ∂ν.restrict (earlierShell p 0 η), Thermal.residualVariance D z z ≤ B*logSize D.N^2/(M*v^2) := by
    filter_upwards [ae_mono Measure.restrict_le_self (Measure.support_mem_ae (μ:=ν)),
      ae_restrict_mem (μ:=ν) (measurableSet_earlierShell p 0 η)] with z hs hz
    have hz' : (p:ℝ)/2 ≤ (z:ℝ) := by linarith only [hηp,hz.2]
    have hv' : v ≤ cdf D z := hCDF.trans (Paper.parisiCDF_monotone D.profile.val hz')
    rw [Thermal.longitudinal_eq_native D]
    have hf := (le_add_of_nonneg_right (physicalThermalSquare_mem D z).1).trans ((hTherm D hβD hD).1 z hs)
    exact hf.trans (div_le_div_of_nonneg_left (mul_nonneg hB.le (sq_nonneg _)) (mul_pos hM (sq_pos_of_pos hv))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hv' 2) hM.le))
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hG₂ (z : Level) (_ : z < p) : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ (1:ℝ)^2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (integrable_const 1) ?_).trans_eq ?_
    · exact .of_forall (fun ω => by simpa using pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D z ω) 4)
    · rw [integral_const,probReal_univ,smul_eq_mul,one_mul,one_pow]
  have hP₂' : (∫ ω, Path.sidePair D q w (2*j) ω ∂Path.law D) ≤ (√P)^2 := by
    rw [sidePair_integral_eq_replicaMoment D hN ht,Real.sq_sqrt hP]
    exact hP₂
  have hB₂ := stemMean_integrable_majorant D hN ht ν (min p q) q p (min_le_left _ _) w j hk hη hv
    (by positivity [F.constant] : 0 ≤ 3*C) (Real.sqrt_nonneg P) zero_le_one hL hCDF
    (hMass le_rfl hη hΔ) (fun _ h => hMass hη.le (hη.trans_le h.1) (hΔ.trans h.1)) hP₂' hG₂ hJ₀
  dsimp only at hB₂
  have hWeighted : weightedJ D p q w j =
      ∫ ω, (Path.law D)[Path.sidePair D q w j|Path.past D (min p q)] ω*
        Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D :=
    integral_congr_ae ((pairProjection_eq_cut D hN ht p q w j).mono fun ω hω =>
      congrArg (fun a : ℝ => a*Path.covarianceForm D p (Path.x D p ω) ω) hω)
  rw [← hWeighted,sidePair_integral_eq_replicaMoment D hN ht,mul_one] at hB₂
  apply stemBudget_of_majorant
  obtain ⟨Z,hZi,hZ₀,hArm,hInt⟩ := hB₂
  have hMassR : replicaMoment D q w (k*j)/L^(k-1) ≤ R/L^(k-1) :=
    div_le_div_of_nonneg_right hR (pow_nonneg hL.le _)
  have hRN := Real.sqrt_le_sqrt (add_le_add
    (le_refl (a:=L*(B*logSize D.N^2/(M*v^2)))) (mul_le_mul_of_nonneg_left hMassR (by norm_num : (0:ℝ) ≤ 4)))
  have hCoef : 0 ≤ 3*C*η := by positivity [F.constant]
  exact ⟨Z,hZi,hZ₀,hArm,hInt.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hRN hCoef) le_rfl) (Real.sqrt_nonneg _))⟩

end
end SKSharp.Energy
