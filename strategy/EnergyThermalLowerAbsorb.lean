module
public import EnergyThermalLowerOrdered
public import WeakClock
public import MovingPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

theorem cutoffEnergy_le_of_actualRun_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {A C G v d E L Z T ε : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (hGap : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p))
    (hZ : 0 ≤ Z) (hε : 0 ≤ ε)
    (hSize : ∀ p : Level, (varianceMap D p:ℝ) ≤ Z*max (p:ℝ) v)
    (hSpan : ∀ p u : Level, p ≤ u → (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε))
    (hTrace : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T)
    (hSmall : incidentVariance D*(4*(thermalBeta D)^2*ε*(v^2)⁻¹+
      16*(thermalBeta D)^2*ε*(C^2/v^2)) ≤ d/2)
    (hError : Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-
        incidentVariance D/2*SKSharp.Heat.Sites.ordinaryRun D clock ht p|)
      (E+L*√(cutoffEnergy D (freeMeasure D) v))) :
    let α := incidentVariance D
    cutoffEnergy D (freeMeasure D) v ≤
      4*((E+α*(Z*scalarFieldSquareConstant (thermalBeta D)/A*(v^2)⁻¹*T+
        thermalFutureCost D A C G v))/d+((L+α*lowerThermalOrderedSlope D A C G v Z T)/d)^2) := by
  intro α
  let ν := freeMeasure D
  let W := cutoffBand v
  let β := thermalBeta D
  let I := cutoffEnergy D ν v
  let A₀ := fun p : Level => d*(cutoffAmplitude D v p)^2
  let F₀ := fun p : Level => (4*β^2)*(weight v p*diagonalFutureEnvelope D p)
  let E₀ := fun p : Level => (4*β^2*ε)*(weight v p*longitudinal D p)
  let F := fun p : Level => F₀ p+E₀ p
  let K := Z*scalarFieldSquareConstant β/A*(v^2)⁻¹
  let S := fun p : Level => K*meanHessianSquare D p
  let O := fun p : Level => weight v p*thermalOrderedResponse D β p
  have hα : 0 ≤ α := clock.2.1.le
  have hI : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨e,heI,he₀,he₁⟩ := hError
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hA₀ : IntegrableOn A₀ W ν :=
    ((cutoffAmplitudeMemLp D hN ht hv 2 (ν:=ν)).integrable_sq.const_mul d).integrableOn
  have hβ := thermalBeta_nonzero_of_clock D clock
  have hf₀ : IntegrableOn F₀ W ν :=
    (weightedDiagonalFutureEnvelope_integrableOn D hN ht hv).const_mul (4*β^2)
  have heInt : IntegrableOn E₀ W ν := by
    have hm := (thermalWeight_continuous hv).measurable.mul (native_longitudinal_continuous D hN ht).measurable
    have hb (p : Level) :
        |weight v p*longitudinal D p| ≤ 4/v^2 := by
      rw [abs_of_nonneg (mul_nonneg (thermalWeight_bound hv p).1 (native_longitudinal_nonneg D p))]
      exact (mul_le_mul (thermalWeight_bound hv p).2 (native_longitudinal_le_four D p)
        (native_longitudinal_nonneg D p) (by positivity)).trans_eq (by ring)
    exact (integrableOn_of_abs_bound (cutoffBand_measurable v) hm (fun p _ => hb p)).const_mul _
  have hf : IntegrableOn F W ν := hf₀.add heInt
  have hs : IntegrableOn S W ν := ((meanHessianSquare_integrable D hN ht).const_mul K).integrableOn
  have hord : IntegrableOn O W ν := weightedOrderedResponse_integrableOn D hN ht
    hβ clock.2.2.2.2.1.monotone hv
  have hp1 : ∀ᵐ p ∂ν, p < (1:Level) := by
    have hAtom1 : ∀ᵐ p ∂ν, p ∉ ({1}:Set Level) := ae_iff.mpr (by simpa using hAtom 1)
    exact hAtom1.mono fun p h => lt_of_le_of_ne p.property.2 h
  have hPoint : ∀ᵐ p ∂ν.restrict W, A₀ p ≤ e p+α*(S p+F p+O p) := by
    filter_upwards [hGap,he₁,ae_mono Measure.restrict_le_self hp1,
      ae_restrict_mem (μ:=ν) (cutoffBand_measurable v)]
      with p hgp hep hp hpW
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
    have hTrace' : a*s ≤ S p := by
      let S₀ := scalarFieldSquareConstant β
      have hS₀ : 0 ≤ S₀ := Real.sqrt_nonneg _
      have hφ := mul_nonneg hS₀ (varianceMap D p).property.1
      have hφ₁ : S₀*(varianceMap D p:ℝ) ≤ (Z*S₀)*(p:ℝ) := by
        have hb := hSize p
        rw [max_eq_left (show v ≤ (p:ℝ) from hpW)] at hb
        exact (mul_le_mul_of_nonneg_left hb hS₀).trans_eq (by ring)
      have hb := (sameLevelTrace_bounds D hN ht clock.2.2.2.2.1.monotone β hβ p).2
      refine (mul_le_mul_of_nonneg_left hb ha).trans ?_
      change a*(S₀*(varianceMap D p:ℝ)*meanHessianCovariance D p) ≤ _
      rw [← mul_assoc]
      refine (scalarWeightedTrace_pointwise D hN ht hv hpW hA hφ hφ₁ hPCDF).trans ?_
      unfold S K
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hv)
          (pow_le_pow_left₀ hv.le hpW 2)) (by positivity)) (meanHessianSquare_nonneg D p)
    have hF : a*f ≤ F p :=
      (mul_le_mul_of_nonneg_left (actualDiagonalFuture_le_of_span D hN ht
        clock.2.2.2.2.1.monotone hβ hε hSpan p) ha).trans_eq (by unfold F F₀ E₀ a; ring)
    exact hx.trans (hR.trans (add_le_add (le_refl (e p)) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hTrace' hF) (show a*o ≤ O p from le_rfl)) hα)))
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
  have h₀ : (∫ p in W, S p ∂ν) ≤ K*T := by
    unfold S
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (meanHessianSquare_integrable D hN ht)
        (.of_forall (meanHessianSquare_nonneg D))).trans hTrace) (by unfold K scalarFieldSquareConstant; positivity)
  have h₁ : (∫ p in W, F p ∂ν) ≤ thermalFutureCost D A C G v+4*β^2*ε*(v^2)⁻¹*I := by
    unfold F
    rw [integral_add hf₀ heInt]
    apply add_le_add (weightedFutureEnvelope_integral_le D hN ht hv hv₁ hA hC hG hν hMean hCDF)
    unfold E₀
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integratedWeightedJ_le_cutoffEnergy D hN ht hv) (by positivity)).trans_eq (by unfold I; ring)
  have h₂ := weightedOrderedResponse_le_of_span D hN ht clock.2.2.2.2.1 hβ hv hv₁ hA hC hG hZ hε hν hMean hCDF hSize hSpan hTrace
  have h := hJ.trans (add_le_add he₀ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hα))
  apply squareRootAbsorption hI hd hSmall
  refine h.trans_eq ?_
  unfold K
  ring

end
end SKSharp.Thermal
