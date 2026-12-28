module
public import SKUpper.MarkedAdapters.IncidentStieltjesSpatialJetsV4
public import SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical Topology
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial
open private terminalLogDensity edgeLogDensity continuationLogDensity bondEnergyLinear energyAffine
  from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private rowPotential_terminal rowPotential_integrable_along_edge measurable_edgeField from
  SKUpper.MarkedAdapters.IncidentShiftAnalysis

private theorem terminalEnergy_disorderJets {m : ℕ} (R : CascadeRow m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : Configuration m) (x : Fin m → ℝ), SpatialLogJetsV4
      (fun g : EuclideanSpace ℝ (Edge m) => rowEnergy R (WithLp.ofLp g) x σ) B := by
  let L := bondEnergyLinear R
  let E (σ : Configuration m) := (EuclideanSpace.proj (𝕜 := ℝ) σ).comp L
  let B := ∑ σ, ‖E σ‖
  refine ⟨B,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro σ x
  let F := fun g : EuclideanSpace ℝ (Edge m) => rowEnergy R (WithLp.ofLp g) x σ
  have hF : F = fun g => rowEnergy R 0 x σ + E σ g := by
    funext g
    exact congrArg (fun z : FiniteStateField (Configuration m) => z σ) (energyAffine R x g)
  have deriv (g) : HasFDerivAt F (E σ) g := hF ▸ (E σ).hasFDerivAt.const_add _
  have he : fderiv ℝ F = fun _ => E σ := funext fun g => (deriv g).fderiv
  have hs : ContDiff ℝ 2 F := hF ▸ contDiff_const.add (E σ).contDiff
  refine ⟨hs,?_⟩
  intro r hr h₂ g
  change ‖iteratedFDeriv ℝ r F g‖ ≤ B
  interval_cases r
  · rw [norm_iteratedFDeriv_one,he]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (E i)) (Finset.mem_univ σ)
  · rw [show 2=1+1 from rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,he]
    simp only [fderiv_fun_const,Pi.zero_apply,norm_zero]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg (E i))

private theorem terminalLog_disorderJets {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x σ, SpatialLogJetsV4
      (fun g : EuclideanSpace ℝ (Edge m) => terminalLogDensity R (WithLp.ofLp g) x σ) C := by
  obtain ⟨P,hP,p⟩ := rowPotential_disorderJetsV4 R hc
  obtain ⟨B,hB,b⟩ := terminalEnergy_disorderJets R
  refine ⟨B+P,add_nonneg hB hP,fun x σ => ?_⟩
  simpa only [terminalLogDensity,← rowPotential_terminal] using (b σ x).sub (p 1 x)

private theorem edgeLog_disorderJets {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (a b : Level) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w, SpatialLogJetsV4
      (fun g : EuclideanSpace ℝ (Edge m) => edgeLogDensity R (WithLp.ofLp g) a b x w) C := by
  by_cases tie : a=b
  · exact ⟨0,le_rfl,fun x w => by simpa only [edgeLogDensity,ite_eq_left tie] using
      (SpatialLogJetsV4.const (E := EuclideanSpace ℝ (Edge m)) 0)⟩
  obtain ⟨P,hP,p⟩ := rowPotential_disorderJetsV4 R hc
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let M := (R.μ : Measure Level).real (Iio b)
  let A := Paper.parisiCDF R.μ a
  refine ⟨(|M| * P + |A| * P) + P * ν.real univ,by positivity,?_⟩
  intro x w
  let f := fun z : Level × EuclideanSpace ℝ (Edge m) => rowPotential R (WithLp.ofLp z.2) z.1 (edgeField R a x w z.1)
  have hm : Measurable f := (Marked.measurable_rowPotential R (fun i => (hc i).measurable)).comp
    (((WithLp.measurable_ofLp 2 _).comp measurable_snd).prodMk (measurable_fst.prodMk
      (IncidentAnalysis.measurable_edgeField R hc measurable_const measurable_fst measurable_const measurable_const)))
  have ix := integral_spatialLogJetsV4 ν f P hP hm (fun z => p z (edgeField R a x w z)) (rowPotential_integrable_along_edge R hc (WithLp.ofLp (0 : EuclideanSpace ℝ (Edge m))) a x w ν)
  simpa only [edgeLogDensity,ite_eq_right tie] using
    (((p b (edgeField R a x w b)).scale M).sub ((p a x).scale A)).sub ix

private theorem nativeRecord_disorderJetsV4 {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z, SpatialLogJetsV4
      (fun g : EuclideanSpace ℝ (Edge m) => continuationLogDensity R (WithLp.ofLp g) q T x z) C := by
  induction T with
  | leaf => exact terminalLog_disorderJets R hc
  | fork U V iu iv =>
    obtain ⟨A,ha,la⟩ := iu
    obtain ⟨B,hb,lb⟩ := iv
    exact ⟨A+B,add_nonneg ha hb,fun x z => (la x z.1).add (lb x z.2)⟩
  | @advance j U iu =>
    obtain ⟨A,ha,la⟩ := edgeLog_disorderJets R hc (q (j+1)) (q j)
    obtain ⟨B,hb,lb⟩ := iu
    exact ⟨A+B,add_nonneg ha hb,fun x z => (la x z.1).add (lb _ z.2)⟩

theorem continuationSpatialLogControlV4 : ContinuationSpatialLogControlV4 := by
  intro m R hr d q _ T
  obtain ⟨B,hB,h⟩ := nativeRecord_disorderJetsV4 R (fun i => (hr.2.2.2 i).2.1) q T
  refine ⟨B.toNNReal,fun x y => ⟨(h x y).1,?_,?_⟩⟩
  · intro g
    simpa only [Real.coe_toNNReal _ hB,norm_iteratedFDeriv_one] using (h x y).2 1 le_rfl (by decide) g
  · intro g
    simpa only [Real.coe_toNNReal _ hB,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using
      (h x y).2 2 (by decide) le_rfl g

theorem weightedNumeratorControlV4 : WeightedNumeratorControlV4 :=
  weightedNumeratorControl_of_continuationLogV4 continuationSpatialLogControlV4

end SKUpper.Marked.IncidentSpatial
