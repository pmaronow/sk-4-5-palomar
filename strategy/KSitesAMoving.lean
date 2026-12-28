module
public import KSitesAnchoredExterior
public import KSitesExteriorSlopeBound

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]

def scalarLinearKernelAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ℝ) : ℝ :=
  let β := siteScalarBeta D
  let ν := parisiFreeMeasure μ D.s
  let t := S.cut 0
  let W := descendantPairWeight D clock ht G i S
  (-(2/β^2))*movingKernelRow β μ t ν W q-commonTwigCorrection β μ t ν W q+
    scalarOffExteriorAlong D clock ht G a b i μ S q

def scalarLinearKernelSlope (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ℝ) : ℝ :=
  let β := siteScalarBeta D
  let ν := parisiFreeMeasure μ D.s
  let t := S.cut 0
  let W := descendantPairWeight D clock ht G i S
  (-(2/β^2))*movingKernelRowSlope β μ t ν W q-commonTwigCorrectionSlope β μ t ν W q+
    scalarOffExteriorSlope D clock ht G a b i μ S q

set_option maxHeartbeats 1300000 in
theorem scalarLinearOff_eq_kernelAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ r,parisiFreeMeasure μ D.s {r}=0)
    (S : Spine (Name O)) (q : ClockLevel) (hq : q<1) (hQ : S.cut 0<q) (hS : S.excludesClock q)
    (hO : (S.pairChart (.inl a) (.inl b) q).orderedForks)
    (hB : Before 0 (S.pairChart (.inl a) (.inl b) q))
    (hR : (S.pairChart (.inl a) (.inl b) q).Reduced)
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val) :
    scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) q) q =
      scalarLinearKernelAlong D clock ht G a b i μ S q := by
  let β := siteScalarBeta D
  let ν := parisiFreeMeasure μ D.s
  let t := S.cut 0
  let W := descendantPairWeight D clock ht G i S
  have h0 : (0:ClockLevel)<q := (show (0:ClockLevel)≤S.cut 0 from (S.cut 0).property.1).trans_lt hQ
  rw [scalarLinearOff_eq_descendants_add_exterior D clock ht G a b hab hG i μ hμ hν S q hq hQ hS hO hB hL,
    ←scalarOffExteriorAlong_eq D clock ht G a b i μ S (scalarPairTree (.inl a) (.inl b) q) hO hB q,
    scalarLinearOffDescendants_eq_kernel D clock ht G a b hab hG i μ hμ hν S q h0 hO hB hR hL]
  change ((∫ z in Ioi t,W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂ν)-
    ∫ r in Ioc 0 t,∫ z in Ioi t,W z*conditionalSquareCovariance β μ z q r ∂ν ∂ν)+
      scalarOffExteriorAlong D clock ht G a b i μ S q=_
  unfold scalarLinearKernelAlong movingKernelRow commonTwigCorrection
  dsimp only
  rw [kernelLevel_coe,←integral_const_mul]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  ring

set_option maxHeartbeats 1100000 in
theorem scalarLinearKernelAlong_hasDerivAt (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (hν : ∀ r,parisiFreeMeasure μ D.s {r}=0)
    (S : Spine (Name O)) {q : ℝ} (hq : q∈Ioo (S.cut 0:ℝ) 1) :
    HasDerivAt (scalarLinearKernelAlong D clock ht G a b i μ S)
      (scalarLinearKernelSlope D clock ht G a b i μ S q) q := by
  let β := siteScalarBeta D
  let ν := parisiFreeMeasure μ D.s
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let t := S.cut 0
  let W := descendantPairWeight D clock ht G i S
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hCDF : ∀ r∈Ioo (0:ℝ) 1,ContinuousAt (parisiCDF μ) r := by
    intro r hr
    let z : ClockLevel := ⟨r,hr.1.le,hr.2.le⟩
    exact parisiCDF_continuousAt_of_noAtom_at μ z
      (parisiMeasure_noAtom_of_free_noAtom μ D.s hs hμ z hr.1 (hν z))
  have hW : Measurable W := (continuous_descendantPairWeight D clock ht G i S).measurable
  obtain ⟨C,hC,hWb⟩ := descendantPairWeight_bound D clock ht G i
  have hi : Integrable W ν := (integrable_const C).mono' hW.aestronglyMeasurable (.of_forall (hWb S))
  have hq₀ : q∈Ioo (0:ℝ) 1 := ⟨t.property.1.trans_lt hq.1,hq.2⟩
  have hK := hasDerivAt_movingKernelRow β hβ μ t ν W hi hq₀ hCDF (hν (kernelLevel q))
  have hT := hasDerivAt_commonTwigCorrection β hβ μ t ν W hW hC (hWb S) hq
  have hE := scalarOffExteriorAlong_hasDerivAt D clock ht G a b i μ S hq
  change HasDerivAt (fun p => (-(2/β^2))*movingKernelRow β μ t ν W p-
    commonTwigCorrection β μ t ν W p+scalarOffExteriorAlong D clock ht G a b i μ S p)
    ((-(2/β^2))*movingKernelRowSlope β μ t ν W q-commonTwigCorrectionSlope β μ t ν W q+
      scalarOffExteriorSlope D clock ht G a b i μ S q) q
  exact ((hK.const_mul (-(2/β^2))).sub hT).add hE

end
end SKSharp.Heat.Sites
