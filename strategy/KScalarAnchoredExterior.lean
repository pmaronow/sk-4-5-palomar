module
public import KScalarExteriorCovariance
public import KScalarSpineContraction

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

variable {X : Type}

def exteriorJointPayoff (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool)
    (q : ℝ) (v : ℝ) : ℝ :=
  if inside then signedContinuationSquare β μ t (kernelLevel q) v
  else conditionalMoment β μ gradientSquare t (kernelLevel q) v

def exteriorJointRate (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool)
    (q : ℝ) (v : ℝ) : ℝ :=
  if inside then squareFieldEndRate β μ t (kernelLevel q) v+
    signedContinuationMass β μ t v*squareEndRate β μ t (kernelLevel q) v
  else squareEndRate β μ t (kernelLevel q) v

def exteriorMassPayoff (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) (v : ℝ) : ℝ :=
  if inside then signedContinuationMass β μ t v else 1

def anchoredExteriorCovariance (β : ℝ) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) (q : ℝ) : ℝ :=
  scalarSpineLift β μ (fun z => A z || B z) 0 S (exteriorJointPayoff β μ t inside q) 0-
    Gamma β μ (kernelLevel q)*scalarSpineLift β μ B 0 S (exteriorMassPayoff β μ t inside) 0

def anchoredExteriorSlope (β : ℝ) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) (q : ℝ) : ℝ :=
  scalarSpineLift β μ (fun z => A z || B z) 0 S (exteriorJointRate β μ t inside q) 0-
    squareEndRate β μ 0 (kernelLevel q) 0*scalarSpineLift β μ B 0 S (exteriorMassPayoff β μ t inside) 0

theorem signedContinuationMass_bound (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (v : ℝ) :
    ‖signedContinuationMass β μ t v‖≤1 := by
  rw [signedContinuationMass,norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ _)).trans (scalarMagnetization_bound β μ t v)

theorem exteriorMassPayoff_bound (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) (v : ℝ) :
    ‖exteriorMassPayoff β μ t inside v‖≤1 := by
  cases inside
  · simp [exteriorMassPayoff]
  · exact signedContinuationMass_bound β μ t v

theorem continuous_signedContinuationMass (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) :
    Continuous (signedContinuationMass β μ t) := by
  have ha : Continuous (fun v : ℝ => (t,v)) := continuous_const.prodMk continuous_id
  change Continuous (fun x => parisiCDF μ t*scalarMagnetization β μ t x)
  exact ((continuous_scalarMagnetization β μ).comp ha).const_mul (parisiCDF μ t)

theorem continuous_exteriorJointPayoff (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) :
    Continuous (Function.uncurry (exteriorJointPayoff β μ t inside)) := by
  have hA : Continuous (fun p : ℝ×ℝ => (t,kernelLevel p.1,p.2)) :=
    continuous_const.prodMk ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hF := (continuous_conditionalMoment β μ gradientSquare).comp hA
  have hD := (continuous_conditionalDerivative β hβ μ gradientSquare).comp hA
  cases inside
  · exact hF
  · exact hD.add (((continuous_signedContinuationMass β μ t).comp continuous_snd).mul hF)

theorem continuous_exteriorJointRate (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) :
    Continuous (Function.uncurry (exteriorJointRate β μ t inside)) := by
  have hA : Continuous (fun p : ℝ×ℝ => (t,kernelLevel p.1,p.2)) :=
    continuous_const.prodMk ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hF := (continuous_squareEndRate β μ).comp hA
  have hD := (continuous_squareFieldEndRate β hβ μ).comp hA
  cases inside
  · exact hF
  · exact hD.add (((continuous_signedContinuationMass β μ t).comp continuous_snd).mul hF)

theorem continuous_exteriorMassPayoff (β : ℝ) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) :
    Continuous (exteriorMassPayoff β μ t inside) := by
  cases inside
  · exact continuous_const
  · exact continuous_signedContinuationMass β μ t

def exteriorPayoffCap (B : ℝ) (R : ℕ → ℝ) : ℝ :=
  jetPrice R (polynomialSpatialDerivative gradientSquare)*Real.exp (B^2)+jetPrice R gradientSquare

def exteriorRateCap (B : ℝ) (R : ℕ → ℝ) : ℝ :=
  B^2*(jetPrice R (polynomialSpatialDerivative hessianSquare)*Real.exp (B^2)+jetPrice R hessianSquare)

def exteriorCovarianceRate (B : ℝ) (R : ℕ → ℝ) : ℝ :=
  B^4*(jetPrice R (polynomialSpatialDerivative (momentDrift0 hessianSquare))*Real.exp (B^2)+
        jetPrice R (polynomialSpatialDerivative (momentDrift1 hessianSquare))*Real.exp (B^2))+
      2*B^2*jetRate B R hessianSquare

theorem exteriorJointPayoff_bound {β B : ℝ} {R : ℕ → ℝ} (hB : β^2≤B^2) (hR : JetCaps β R)
    (hR₀ : ∀ n,0≤R n) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) (q v : ℝ) :
    ‖exteriorJointPayoff β μ t inside q v‖≤exteriorPayoffCap B R := by
  let H := conditionalMoment β μ gradientSquare t (kernelLevel q) v
  have hF : ‖H‖≤jetPrice R gradientSquare := hR.conditional μ _ _ _ _
  have hD := conditionalDerivative_common hR hB μ gradientSquare t (kernelLevel q) v
  cases inside
  · exact hF.trans (le_add_of_nonneg_left (mul_nonneg (jetPrice_nonneg _ hR₀) (Real.exp_pos _).le))
  · change ‖conditionalDerivative β μ gradientSquare t (kernelLevel q) v+signedContinuationMass β μ t v*H‖≤_
    refine (norm_add_le _ _).trans (add_le_add hD ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (signedContinuationMass_bound β μ t v)).trans hF

theorem exteriorJointRate_bound {β B : ℝ} {R : ℕ → ℝ} (hB : β^2≤B^2) (hR : JetCaps β R)
    (hR₀ : ∀ n,0≤R n) (μ : Paper.ParisiMeasure) (t : ClockLevel) (inside : Bool) (q v : ℝ) :
    ‖exteriorJointRate β μ t inside q v‖≤exteriorRateCap B R := by
  have hF := squareEndRate_bound hB hR μ t (kernelLevel q) v
  have hD := squareFieldEndRate_bound hB hR μ t (kernelLevel q) v
  have he : exteriorRateCap B R =
      B^2*(jetPrice R (polynomialSpatialDerivative hessianSquare)*Real.exp (B^2))+B^2*jetPrice R hessianSquare := by
    unfold exteriorRateCap
    ring
  rw [he]
  cases inside
  · exact hF.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (mul_nonneg (jetPrice_nonneg _ hR₀) (Real.exp_pos _).le)))
  · change ‖squareFieldEndRate β μ t (kernelLevel q) v+
      signedContinuationMass β μ t v*squareEndRate β μ t (kernelLevel q) v‖≤_
    refine (norm_add_le _ _).trans (add_le_add hD ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (signedContinuationMass_bound β μ t v)).trans hF

set_option maxHeartbeats 1100000 in
theorem anchoredExteriorCovariance_hasDerivAt (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) {q : ℝ} (hq : q∈Ioo (t:ℝ) 1) :
    HasDerivAt (anchoredExteriorCovariance β μ A B t inside S) (anchoredExteriorSlope β μ A B t inside S q) q := by
  have hA := continuous_exteriorJointPayoff β hβ μ t inside
  have hR := continuous_exteriorJointRate β hβ μ t inside
  have h (u : ℝ) (hu : u∈Ioo (t:ℝ) 1) (v : ℝ) :
      HasDerivAt (fun s => exteriorJointPayoff β μ t inside s v) (exteriorJointRate β μ t inside u v) u := by
    cases inside
    · exact hasDerivAt_conditionalMoment_square_end β hβ μ t v hu
    · exact signedContinuationSquare_hasDerivAt β hβ μ t v hu
  let C := uniformSpatialConstant β
  have hC (n : ℕ) : 0≤C n := (uniformSpatialConstant_pos β n).le
  have hF (u : ℝ) : Continuous (exteriorJointPayoff β μ t inside u) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using hA.comp
      (continuous_const.prodMk (continuous_id : Continuous (fun v : ℝ => v)) : Continuous (fun v : ℝ => (u,v)))
  have hD (u : ℝ) : Continuous (exteriorJointRate β μ t inside u) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using hR.comp
      (continuous_const.prodMk (continuous_id : Continuous (fun v : ℝ => v)) : Continuous (fun v : ℝ => (u,v)))
  have he := hasDerivAt_scalarSpineLift β hβ μ (fun z => A z || B z) 0 S
    (exteriorJointPayoff β μ t inside) (exteriorJointRate β μ t inside) hF hD
    (exteriorJointPayoff_bound (B := β) le_rfl (singleJetCaps β) hC μ t inside)
    (exteriorJointRate_bound (B := β) le_rfl (singleJetCaps β) hC μ t inside) hq h 0
  have hΓ := hasDerivAt_Gamma_squareEndRate β hβ μ
    (show q∈Ioo (0:ℝ) 1 from ⟨t.property.1.trans_lt hq.1,hq.2⟩)
  exact he.sub (hΓ.mul_const (scalarSpineLift β μ B 0 S (exteriorMassPayoff β μ t inside) 0))

end
end SKSharp.Scalar
