module
public import EnergyThermalActualAbsorb
public import MovingPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

theorem cutoffEnergy_le_of_actualRun (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {A C G v d E L : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (hGap : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p))
    (hError : Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-
        incidentVariance D/2*SKSharp.Heat.Sites.ordinaryRun D clock ht p|)
      (E+L*√(cutoffEnergy D (freeMeasure D) v))) :
    let α := incidentVariance D
    cutoffEnergy D (freeMeasure D) v ≤
      4*((E+α*(thermalTraceCost D A C v+thermalFutureCost D A C G v))/d+
        ((L+α*thermalOrderedSlope D A C G v)/d)^2) := by
  intro α
  let ν := freeMeasure D
  let W := cutoffBand v
  let β := thermalBeta D
  let I := cutoffEnergy D ν v
  let A₀ := fun p : Level => d*(cutoffAmplitude D v p)^2
  let F := fun p : Level => (4*β^2)*(weight v p*diagonalFutureEnvelope D p)
  let S := cutoffTraceEnvelope D A
  let O := fun p : Level => weight v p*thermalOrderedResponse D β p
  have hα : 0 ≤ α := clock.2.1.le
  have hI : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨e,heI,he₀,he₁⟩ := hError
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hA₀ : IntegrableOn A₀ W ν :=
    ((cutoffAmplitudeMemLp D hN ht hv 2 (ν:=ν)).integrable_sq.const_mul d).integrableOn
  have hf : IntegrableOn F W ν := (weightedDiagonalFutureEnvelope_integrableOn D hN ht hv).const_mul (4*β^2)
  have hs : IntegrableOn S W ν := cutoffTraceEnvelope_integrableOn D hv A
  have hord : IntegrableOn O W ν := weightedOrderedResponse_integrableOn D hN ht
    (thermalBeta_nonzero_of_clock D clock) clock.2.2.2.2.1.monotone hv
  have hp1 : ∀ᵐ p ∂ν, p < (1:Level) := by
    have hAtom1 : ∀ᵐ p ∂ν, p ∉ ({1}:Set Level) := ae_iff.mpr (by simpa using hAtom 1)
    exact hAtom1.mono fun p h => lt_of_le_of_ne p.property.2 h
  have hpS : ∀ᵐ p ∂ν, p ∈ freeSupport D := Measure.support_mem_ae
  have hPoint : ∀ᵐ p ∂ν.restrict W, A₀ p ≤ e p+α*(S p+F p+O p) := by
    filter_upwards [hGap,he₁,ae_mono Measure.restrict_le_self hp1,
      ae_mono Measure.restrict_le_self hpS,ae_restrict_mem (μ:=ν) (cutoffBand_measurable v)]
      with p hgp hep hp hpS hpW
    let j := longitudinal D p
    let c := scalarDiagonalCoefficient β (imageProfile D) (varianceMap D p) (cdf D p)
    let f := ∫ u in Ioi p, coefficientSameFuture β (imageProfile D) (varianceMap D p) (varianceMap D u)*
      residualVariance D p u ∂ν
    let s := sameLevelTrace D β p
    let o := thermalOrderedResponse D β p
    let U := SKSharp.Heat.Sites.ordinaryRun D clock ht p
    let a := weight v p
    have hJ : 0 ≤ j := native_longitudinal_nonneg D p
    have ha : 0 ≤ a := (thermalWeight_bound hv p).1
    have hEq : U/2 = c*j+f+s+o := ordinaryRun_div_two_eq D hN ht clock hAtom hp
    have hE : (1-α*c)*j = (j-α/2*U)+α*(f+s+o) := by
      calc
        (1-α*c)*j = j-α*(U/2)+α*(f+s+o) := by rw [hEq]; ring
        _ = _ := by ring
    have hR : a*((1-α*c)*j) ≤ e p+α*(a*s+a*f+a*o) := by
      rw [hE,mul_add]
      have t := add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self (j-α/2*U)) ha).trans hep.2)
        (le_of_eq (by ring : a*(α*(f+s+o)) = α*(a*s+a*f+a*o)))
      exact t
    have hx : A₀ p ≤ a*((1-α*c)*j) := by
      have hprod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgp hJ) ha
      refine (le_of_eq ?_).trans hprod
      have hpv : v ≤ (p:ℝ) := hpW
      have hp₀ : 0 < (p:ℝ) := hv.trans_le hpv
      unfold A₀ cutoffAmplitude a weight
      rw [max_eq_left hpv,mul_pow,Real.sq_sqrt hJ]
      field_simp [hp₀.ne']
    have hPCDF : A*(p:ℝ) ≤ cdf D p := hCDF p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hpW,p.property.2⟩
    have hTrace : a*s ≤ S p :=
      weightedTrace_le_cutoffTraceEnvelope D hN ht clock hAtom hv hA hpW hpS hPCDF
    have hF : a*f ≤ F p :=
      (mul_le_mul_of_nonneg_left (actualDiagonalFuture_le D hN ht clock
        (thermalBeta_nonzero_of_clock D clock) p) ha).trans_eq (by unfold F a; ring)
    exact hx.trans (hR.trans (add_le_add (le_refl (e p)) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hTrace hF) (show a*o ≤ O p from le_rfl)) hα)))
  have hJ : d*I ≤ (∫ p in W, e p ∂ν)+α*((∫ p in W, S p ∂ν)+(∫ p in W, F p ∂ν)+(∫ p in W, O p ∂ν)) := by
    unfold I
    rw [cutoffEnergy_eq_band D ν hv,← integral_const_mul]
    calc
      _ ≤ ∫ p in W, e p+α*(S p+F p+O p) ∂ν :=
        integral_mono_ae hA₀ (heI.add (((hs.add hf).add hord).const_mul α)) hPoint
      _ = _ := by
        calc
          _ = (∫ p in W, e p ∂ν)+∫ p in W, α*(S p+F p+O p) ∂ν :=
            integral_add heI (((hs.add hf).add hord).const_mul α)
          _ = _ := by
            rw [integral_const_mul]
            congr 2
            exact (integral_add (hs.add hf) hord).trans
              (congrArg (fun a : ℝ => a+(∫ p in W, O p ∂ν)) (integral_add hs hf))
  have h₀ := cutoffTraceEnvelope_integral_le D hv hv₁ hA hC hν
  have h₁ := weightedFutureEnvelope_integral_le D hN ht hv hv₁ hA hC hG hν hMean hCDF
  have h₂ := weightedOrderedResponse_le_of_clock D hN ht clock hAtom hv hv₁ hA hC hG hν hMean hCDF
  have h := hJ.trans (add_le_add he₀ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hα))
  apply squareRootAbsorption hI hd (show (0:ℝ) ≤ d/2 by positivity)
  refine h.trans_eq ?_
  ring

end
end SKSharp.Thermal
