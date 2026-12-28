module
public import SKUpper.MarkedAdapters.IncidentBondHeatV3
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import SKUpper.Marked.Normalization
import SKUpper.Marked.SourceChargeFuture
import Mathlib.Probability.Kernel.Composition.WithDensity
public import FourPapersCommon.GaussianSelectedMovingZeroHeat
import QuantitativePaper.VectorInterpolationNoise
import FourPapersCommon.FiniteStateCascadeAllJets
import FourPapersCommon.FiniteStateCascadeCovarianceComparison
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.GenericFiniteStateCascadeEndpointContinuity
import FourPapersCommon.SmoothUniformLimit
import FRSB.ForwardIntegralSmooth
import QuantitativeFollowup.GaussianShiftMassStability
import QuantitativeFollowup.SupportingNativeRestartFieldDerivativeLocalLimit
import QuantitativePaper.NormalizedExponentialObservableJets

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy

private theorem axis_apply_self (ζ : SourceParameters) (color : Fin 2) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    (sourceAxis ζ color x color : ℝ) = x := by
  simp [sourceAxis, sourceParameter, Set.projIcc_of_mem _ hx]

private theorem axis_at_entered_parameter (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  unfold sourceAxis sourceParameter
  rw [Set.projIcc_of_mem _ (ζ color).property, Function.update_eq_self]

private theorem row_at_entered_parameter (D : Trial) (ζ : SourceParameters) (color : Fin 2) :
    incidentOnlyRow D ζ color (ζ color : ℝ) = twoProbeRow D ζ := by
  simp only [incidentOnlyRow, axis_at_entered_parameter]

private theorem incident_axis_admissible (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (h : ∀ η : SourceParameters, AdmissibleRow (twoProbeRow D η)) (x : ℝ) :
    AdmissibleRow (incidentOnlyRow D ζ color x) :=
  ⟨(h ζ).1, (h ζ).2.1, (h (sourceAxis ζ color x)).2.2.1, (h ζ).2.2.2⟩

@[expose] public def incidentMask (D : Trial) (color : Fin 2) (e : Edge ((D.N - 1) + 2)) : Bool :=
  decide (e.val.1.val < D.N - 1 ∧ e.val.2.val = D.N - 1 + color.val)

private theorem incidentMask_iff_edge (D : Trial) (color : Fin 2)
    (e : Edge ((D.N - 1) + 2)) :
    incidentMask D color e = true ↔ ∃ i, sourceEdge D color i = e := by
  simp only [incidentMask, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hj⟩
    exact ⟨⟨e.val.1.val, hi⟩, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hj.symm))⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.isLt, rfl⟩

private theorem incident_variance_scale (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) (e : Edge ((D.N - 1) + 2)) :
    (incidentOnlyRow D ζ color x).bondVar e =
      (incidentOnlyRow D ζ color 1).bondVar e * (if incidentMask D color e then x else 1) := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hother (j : Fin 2) (hj : j ≠ color) (u : ℝ) : sourceAxis ζ color u j = ζ j :=
    Function.update_of_ne hj _ _
  by_cases he : e.val.2.val < D.N - 1
  · have hne : e.val.2.val ≠ D.N - 1 + color.val := by omega
    simp [incidentOnlyRow, twoProbeRow, incidentMask, he, hne]
  by_cases hi : e.val.1.val < D.N - 1
  · let j : Fin 2 := ⟨e.val.2.val - (D.N - 1), by have := e.val.2.isLt; omega⟩
    have hj : D.N - 1 + j.val = e.val.2.val := by dsimp [j]; omega
    have hmask : e.val.2.val = D.N - 1 + color.val ↔ j = color := by
      rw [← hj, Nat.add_left_cancel_iff, Fin.val_inj]
    have hvariance (u : ℝ) : (incidentOnlyRow D ζ color u).bondVar e =
        (sourceAxis ζ color u j : ℝ) * incidentVariance D / (D.N - 1 : ℕ) := by
      simp only [incidentOnlyRow, twoProbeRow, ite_eq_right he, ite_eq_left hi]
      by_cases hj0 : j = 0
      · simp [← hj, hj0]
      · have hj1 : j = 1 := by omega
        simp [← hj, hj1]
    rw [hvariance x, hvariance 1]
    simp only [incidentMask, hi, true_and, decide_eq_true_eq, hmask]
    by_cases h : j = color
    · rw [ite_eq_left h]
      rw [h, axis_apply_self _ _ hx, axis_apply_self _ _ h1, one_mul]
      ring
    · rw [ite_eq_right h, hother j h x, hother j h 1, mul_one]
  · simp [incidentOnlyRow, twoProbeRow, he, hi]

private theorem incident_pair_average (D : Trial) (color : Fin 2) (q : Level)
    (σ τ : SourceSpin D) :
    sourcePairTest D color (fun _ => sourceRestOverlap D) q σ τ =
      (∑ i : Fin (D.N - 1), sourceIncidentFeature D color i σ *
        sourceIncidentFeature D color i τ) / (D.N - 1 : ℕ) := by
  unfold sourcePairTest sourceRestOverlap overlap sourceIncidentFeature sourceProbeFeature
  simp only [div_eq_mul_inv, one_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem incident_edge_variance_at_one (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N - 1)) :
    (incidentOnlyRow D ζ color 1).bondVar (sourceEdge D color i) =
      incidentVariance D / (D.N - 1 : ℕ) := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hrest : ¬ D.N - 1 + color.val < D.N - 1 := by omega
  simp only [incidentOnlyRow, twoProbeRow, sourceEdge, ite_eq_right hrest, ite_eq_left i.isLt, Nat.add_eq_left]
  by_cases h : color = 0
  · subst color
    simp [axis_apply_self ζ 0 h1]
  · have hcolor : color = 1 := by omega
    subst color
    simp [axis_apply_self ζ 1 h1]

private theorem incident_pair_contraction (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (q : Level) (σ τ : SourceSpin D) :
    (∑ i : Fin (D.N - 1), (incidentOnlyRow D ζ color 1).bondVar (sourceEdge D color i) *
      (sourceIncidentFeature D color i σ * sourceIncidentFeature D color i τ)) =
      incidentVariance D * sourcePairTest D color (fun _ => sourceRestOverlap D) q σ τ := by
  simp_rw [incident_edge_variance_at_one]
  rw [← Finset.mul_sum, incident_pair_average]
  ring

private theorem square_sum_incident_features {k : ℕ} (f : Fin k → ℝ)
    (hf : ∀ i, f i ^ 2 = 1) :
    (∑ i, f i)^2 = (k : ℝ) +
      ∑ i, ∑ j, if i = j then 0 else f i * f j := by
  classical
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit (i j : Fin k) : f i * f j =
      (if i = j then 1 else 0) + (if i = j then 0 else f i * f j) := by
    by_cases h : i = j
    · subst j
      simpa only [ite_true, add_zero, ← pow_two] using hf i
    · simp [h]
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k,
        ((if i = j then (1 : ℝ) else 0) + (if i = j then 0 else f i * f j)) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem ranked_curvature_split (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (hk : 0 < k)
    (f : Fin k → ℝ) (hf : ∀ i, f i ^ 2 = 1)
    (M C F : AddressChoice v → ℝ)
    (hC : Integrable C (addressRankMeasure D T)) (hF : Integrable F (addressRankMeasure D T)) :
    let ω := addressRankMeasure D T
    ((∑ i, f i) - (∫ a, M a ∂ω))^2 - (∫ a, 1 - C a - F a ∂ω) =
      D.s + (∑ i, ∑ j, if i = j then 0 else f i * f j) -
        2 * (∑ i, f i) * (∫ a, M a ∂ω) +
        (∫ a, M a ∂ω)^2 + (∫ a, C a ∂ω) + (∫ a, F a ∂ω) := by
  intro ω
  have : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  have hu : (∫ _ : AddressChoice v, (1 : ℝ) ∂ω) = (k : ℝ) - D.s := by
    rw [integral_const, smul_eq_mul, mul_one]
    exact Marked.addressRankMeasure_real_univ_eq D T hk
  have hInt : Integrable (fun a => 1 - C a) ω := (integrable_const (1 : ℝ)).sub hC
  have h₁ : (∫ a, 1 - C a ∂ω) = (∫ _ : AddressChoice v, (1 : ℝ) ∂ω) - ∫ a, C a ∂ω :=
    integral_sub (integrable_const (1 : ℝ)) hC
  have h₂ : (∫ a, 1 - C a - F a ∂ω) = (∫ a, 1 - C a ∂ω) - ∫ a, F a ∂ω :=
    integral_sub hInt hF
  rw [h₂, h₁, hu]
  calc
    _ = (∑ i, f i)^2 - 2 * (∑ i, f i) * (∫ a, M a ∂ω) + (∫ a, M a ∂ω)^2 -
      ((k : ℝ) - D.s) + (∫ a, C a ∂ω) + (∫ a, F a ∂ω) := by ring
    _ = _ := by rw [square_sum_incident_features f hf]; ring

private theorem selected_scale_coordinate {E : Type} [Fintype E] [DecidableEq E]
    (p : E → Bool) (x : ℝ) (g : EuclideanSpace ℝ E) (e : E) :
    gaussianSelectedScale p x g e = (if p e then Real.sqrt x else 1) * g e := by
  rw [gaussianSelectedScale_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : E => ℝ) e) (∑ i,
    ((if p i then Real.sqrt x else 1) * g i) • EuclideanSpace.basisFun E ℝ i) = _
  simp only [map_sum, PiLp.proj_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem incident_energy_scale (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2)))
    (y : Fin ((D.N - 1) + 2) → ℝ) (σ : SourceSpin D) :
    rowEnergy (incidentOnlyRow D ζ color x) (WithLp.ofLp g) y σ =
      rowEnergy (incidentOnlyRow D ζ color 1)
        (WithLp.ofLp (gaussianSelectedScale (incidentMask D color) x g)) y σ := by
  unfold rowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hc : 0 ≤ if incidentMask D color e then x else (1 : ℝ) := by
    split_ifs
    · exact hx.1
    · exact zero_le_one
  have hs : Real.sqrt (if incidentMask D color e then x else (1 : ℝ)) =
      (if incidentMask D color e then Real.sqrt x else 1) := by
    split_ifs <;> simp
  rw [incident_variance_scale D ζ color hx, Real.sqrt_mul' _ hc, hs]
  change (_ * g e + _) * _ * _ = (_ * (gaussianSelectedScale (incidentMask D color) x g e) + _) * _ * _
  rw [selected_scale_coordinate]
  simp only [mul_assoc, incidentOnlyRow, twoProbeRow]

private theorem edgeField_eq_of_clock {m : ℕ} {R S : CascadeRow m} (h : R.clock = S.clock) :
    edgeField R = edgeField S := by
  funext a y w b i
  simp only [edgeField, h]

private theorem rowPotential_eq_of_terminalEnergy {m : ℕ} {R S : CascadeRow m}
    {g g' : Couplings m} (hμ : R.μ = S.μ) (hclock : R.clock = S.clock)
    (hEnergy : rowEnergy R g = rowEnergy S g') :
    rowPotential R g = rowPotential S g' := by
  have hgrid (a : Level) (n j : ℕ) :
      gridPotential R g a n j = gridPotential S g' a n j := by
    induction j with
    | zero => funext x; simp only [gridPotential, hEnergy]
    | succ j ih => funext x; simp only [gridPotential, hμ, edgeField_eq_of_clock hclock, ih]
  funext a y
  simp only [rowPotential, hgrid]

private theorem rowEnergy_on_bond_line {m : ℕ} (R : CascadeRow m) (e : Edge m)
    (g : EuclideanSpace ℝ (Edge m)) (t : ℝ) :
    rowEnergy R (WithLp.ofLp (g + t • EuclideanSpace.basisFun (Edge m) ℝ e)) =
      rowEnergy (rowBondPerturbation R e (Real.sqrt (R.bondVar e) * t)) (WithLp.ofLp g) := by
  funext x σ
  unfold rowEnergy rowBondPerturbation
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hgj : (g + t • EuclideanSpace.basisFun (Edge m) ℝ e) j =
      g j + (if j = e then t else 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  change ((Real.sqrt (R.bondVar j) * (g + t • EuclideanSpace.basisFun (Edge m) ℝ e) j +
    R.bondShift j) * _ * _) =
    ((Real.sqrt (R.bondVar j) * g j +
      (if j = e then R.bondShift j + Real.sqrt (R.bondVar e) * t else R.bondShift j)) * _ * _)
  rw [hgj]
  by_cases h : j = e
  · subst j
    simp only [ite_true]
    ring
  · simp only [ite_eq_right h, add_zero]

private theorem rowPotential_on_bond_line {m : ℕ} (R : CascadeRow m) (e : Edge m)
    (g : EuclideanSpace ℝ (Edge m)) (t : ℝ) :
    rowPotential R (WithLp.ofLp (g + t • EuclideanSpace.basisFun (Edge m) ℝ e)) =
      rowPotential (rowBondPerturbation R e (Real.sqrt (R.bondVar e) * t)) (WithLp.ofLp g) :=
  rowPotential_eq_of_terminalEnergy rfl rfl (rowEnergy_on_bond_line R e g t)

private theorem continuation_eq_of_terminalEnergy {m : ℕ} {R S : CascadeRow m}
    {g g' : Couplings m} (hμ : R.μ = S.μ) (hs : R.s = S.s) (hclock : R.clock = S.clock)
    (hEnergy : rowEnergy R g = rowEnergy S g') (q : ℕ → Level) {j : ℕ}
    (T : FiniteTerminalGenealogy j) :
    treeContinuation R g q T = treeContinuation S g' q T := by
  have hU := rowPotential_eq_of_terminalEnergy hμ hclock hEnergy
  have he := edgeField_eq_of_clock hclock
  have hEdge : freshEdge R g = freshEdge S g' := by
    funext a b y
    simp only [freshEdge, hμ, hs, hU, he]
  induction T with
  | leaf => funext y; simp only [treeContinuation, rowGibbs, hEnergy]
  | fork T U ihT ihU => funext y; simp only [treeContinuation, ihT, ihU]
  | advance T ih => funext y; simp only [treeContinuation, hEdge, he, ih]

private def edgeLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
      Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q) ∂
        QuantitativeFollowup.parisiFreeMeasure R.μ R.s

set_option maxHeartbeats 500000 in
private theorem measurable_edgeLogDensity {m : ℕ} (R : CascadeRow m) (a b : Level)
    (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
      edgeLogDensity R z.1.1 a b z.1.2 z.2) := by
  let ψ : RowEntrance m × VectorBrownianSample m → RowEdgeParameters m × VectorBrownianSample m :=
    fun z => ((z.1.1, a, b, z.1.2), z.2)
  have hψ : Measurable ψ := by dsimp only [ψ]; fun_prop
  have h := (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp hψ
  have he (z : RowEntrance m × VectorBrownianSample m) :
      Real.log ((Function.uncurry (rowEdgeDensity R) (ψ z)).toReal) =
        edgeLogDensity R z.1.1 a b z.1.2 z.2 := by
    change Real.log (ENNReal.ofReal (Real.exp (edgeLogDensity R z.1.1 a b z.1.2 z.2))).toReal = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hm : Measurable (fun z => Real.log ((Function.uncurry (rowEdgeDensity R) (ψ z)).toReal)) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp h)
  exact (funext he) ▸ hm

private def terminalLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) : ℝ :=
  rowEnergy R g x σ - Real.log (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ))

private theorem terminalLogDensity_exp {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    Real.exp (terminalLogDensity R g x σ) =
      Real.exp (rowEnergy R g x σ) / (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) := by
  rw [terminalLogDensity, Real.exp_sub, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem measurable_terminalLogDensity {m : ℕ} (R : CascadeRow m) :
    Measurable (fun z : RowEntrance m × Configuration m => terminalLogDensity R z.1.1 z.1.2 z.2) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (measurable_rowEnergy R σ).sub (Real.measurable_log.comp
    (Finset.measurable_sum _ fun τ _ => (measurable_rowEnergy R τ).exp))

private def continuationLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) : (Fin m → ℝ) → RowRecords m T → ℝ :=
  match T with
  | .leaf => fun x σ => terminalLogDensity R g x σ
  | .fork U V => fun x z => continuationLogDensity R g q U x z.1 + continuationLogDensity R g q V x z.2
  | @FiniteTerminalGenealogy.advance j U => fun x z => edgeLogDensity R g (q (j+1)) (q j) x z.1 +
      continuationLogDensity R g q U (edgeField R (q (j+1)) x z.1 (q j)) z.2
termination_by structural T

private theorem measurable_continuationLogDensity {m j : ℕ} (R : CascadeRow m)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEntrance m × RowRecords m T =>
      continuationLogDensity R z.1.1 q T z.1.2 z.2) := by
  induction T with
  | leaf => exact measurable_terminalLogDensity R
  | fork U V ihU ihV =>
    simp only [continuationLogDensity]
    exact (ihU.comp (measurable_fst.prodMk measurable_snd.fst)).add
      (ihV.comp (measurable_fst.prodMk measurable_snd.snd))
  | @advance j U ih =>
    simp only [continuationLogDensity]
    have hm := measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : RowEntrance m × RowRecords m (.advance U) => z.2.1))
    exact ((measurable_edgeLogDensity R (q (j+1)) (q j) hc).comp hm).add
      (ih.comp (((measurable_advanceRowEntrance R (q (j+1)) (q j)).comp hm).prodMk measurable_snd.snd))

private theorem referenceContinuation_finite (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf => rw [referenceContinuation]; infer_instance
  | fork U V ihU ihV => rw [referenceContinuation]; infer_instance
  | advance U ih => rw [referenceContinuation]; infer_instance

set_option maxHeartbeats 900000 in
private theorem continuation_reference_density {m j : ℕ} (R : CascadeRow m)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i))
    (g : Couplings m) (x : Fin m → ℝ) :
    treeContinuation R g q T x = (referenceContinuation m T).withDensity
      (fun z => ENNReal.ofReal (Real.exp (continuationLogDensity R g q T x z))) := by
  induction T generalizing x with
  | leaf =>
    simp only [treeContinuation, referenceContinuation, continuationLogDensity, rowGibbs,
      terminalLogDensity_exp]
  | fork U V ihU ihV =>
    have := referenceContinuation_finite m U
    have := referenceContinuation_finite m V
    have hm (j : ℕ) (W : FiniteTerminalGenealogy j) :
        Measurable (fun z => ENNReal.ofReal (Real.exp (continuationLogDensity R g q W x z))) :=
      ((measurable_continuationLogDensity R q W hc).comp
        (measurable_prodMk_left (x := (g,x)))).exp.ennreal_ofReal
    rw [treeContinuation, ihU, ihV, prod_withDensity (hm _ U) (hm _ V)]
    simp only [referenceContinuation, continuationLogDensity, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  | @advance j U ih =>
    let b := q j
    let a := q (j+1)
    let μ := vectorBrownianMeasure m
    let ν := referenceContinuation m U
    have : IsFiniteMeasure ν := referenceContinuation_finite m U
    let f := fun w => ENNReal.ofReal (Real.exp (edgeLogDensity R g a b x w))
    let F := fun (w : VectorBrownianSample m) (z : RowRecords m U) =>
      ENNReal.ofReal (Real.exp (continuationLogDensity R g q U (edgeField R a x w b) z))
    have hf : Measurable f :=
      ((measurable_edgeLogDensity R a b hc).comp
        (measurable_prodMk_left (x := (g,x)))).exp.ennreal_ofReal
    have harg : Measurable (fun z : VectorBrownianSample m × RowRecords m U => ((g,x),z.1)) :=
      measurable_const.prodMk measurable_fst
    have hF : Measurable (Function.uncurry F) :=
      ((measurable_continuationLogDensity R q U hc).comp
        (((measurable_advanceRowEntrance R a b).comp harg).prodMk measurable_snd)).exp.ennreal_ofReal
    let κ := Kernel.const (VectorBrownianSample m) ν
    have : IsSFiniteKernel (κ.withDensity F) :=
      Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
    have h : treeContinuation R g q (.advance U) x = (μ.withDensity f) ⊗ₘ (κ.withDensity F) := by
      rw [measure_compProd_eq_bind_record, treeContinuation]
      change Measure.bind (μ.withDensity f) _ = Measure.bind (μ.withDensity f) _
      congr 1
      funext w
      rw [Kernel.withDensity_apply _ hF, Kernel.const_apply, ih]
    rw [h, Measure.withDensity_compProd_withDensity hf hF, Measure.compProd_const]
    simp only [μ, ν, f, F, a, b, referenceContinuation, continuationLogDensity,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

@[expose] public def readTreeTest (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (y : RowRecords ((D.N - 1) + 2) G.tree) : ℝ :=
  P (fun i => spinAt (G.labels i) y)

private theorem measurable_readTreeTest (D : Trial) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) : Measurable (readTreeTest D G P) :=
  Measurable.of_discrete.comp <| measurable_pi_iff.mpr
    (fun i => measurable_observationLeafSpin G.tree (G.labels i))

@[expose] public def rootWeight {m : ℕ} (R : CascadeRow m) (g : EuclideanSpace ℝ (Edge m)) : ℝ :=
  Real.exp (R.s * rowPotential R (WithLp.ofLp g) 0 0)

@[expose] public def weightedTreeTest (D : Trial) (R : CascadeRow ((D.N - 1) + 2)) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2))) : ℝ :=
  rootWeight R g * (∫ y, readTreeTest D G P y ∂treeContinuation R (WithLp.ofLp g) G.level G.tree 0)

private theorem rawLaw_integral_records {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) [SFinite (rowRoot R)]
    (F : RowRecords m T → ℝ)
    (hInt : Integrable (F ∘ Prod.snd) (rawLaw R q T)) :
    (∫ z, (F ∘ Prod.snd) z ∂rawLaw R q T) =
      ∫ g, ∫ y, F y ∂treeContinuation R g q T 0 ∂rowRoot R := by
  let e := rowScheduleKernel R q
  let K := rowRootRecordKernel R q e T
  have hU := Marked.measurable_rowPotential R hc
  have hA := rowScheduleKernel_apply R q hc hU
  let := rowRecordKernel_sfinite R q e (fun d => (inferInstance : IsSFiniteKernel (rowScheduleKernel R q d))) T
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap _ _
  have hK (g : Couplings m) : K g = treeContinuation R g q T 0 := by
    dsimp only [K, rowRootRecordKernel]
    exact (Kernel.comap_apply _ _ _).trans <|
      rowRecordKernel_eq_treeContinuation_of_sfinite R q e
        (fun d => (inferInstance : IsSFiniteKernel (rowScheduleKernel R q d))) hA T (g,0)
  have hlaw : rawLaw R q T = rowRoot R ⊗ₘ K := by
    rw [measure_compProd_eq_bind_record, rawLaw]
    simp_rw [hK]
  rw [hlaw] at hInt ⊢
  rw [Measure.integral_compProd hInt]
  simp only [Function.comp_apply, hK]

private theorem integral_continuation_measurable {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i))
    (F : RowRecords m T → ℝ) (hF : Measurable F) :
    StronglyMeasurable (fun g => ∫ y, F y ∂treeContinuation R g q T 0) := by
  let K := rowRootRecordKernel R q (rowScheduleKernel R q) T
  let := rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) T
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap _ _
  have h (g : Couplings m) : treeContinuation R g q T 0 = K g := by
    dsimp only [K, rowRootRecordKernel]
    rw [Kernel.comap_apply, rowRecordKernel_eq_treeContinuation_of_sfinite R q
      (rowScheduleKernel R q) (fun _ => inferInstance)
      (rowScheduleKernel_apply R q hc (Marked.measurable_rowPotential R hc)) T (g,0)]
  simpa only [h] using hF.stronglyMeasurable.integral_kernel (κ := K)

private theorem integral_stdGaussian_couplings {m : ℕ} (H : Couplings m → ℝ)
    (hm : StronglyMeasurable H) :
    (∫ g : EuclideanSpace ℝ (Edge m), H (WithLp.ofLp g) ∂stdGaussian _) =
      ∫ g, H g ∂couplingLaw m := by
  let μ := stdGaussian (EuclideanSpace ℝ (Edge m))
  have hmap : μ.map (WithLp.ofLp (p := 2) (V := Couplings m)) = couplingLaw m :=
    stdGaussian_map_ofLp
  have hmeas : Measurable (WithLp.ofLp (p := 2) (V := Couplings m)) := WithLp.measurable_ofLp 2 _
  exact (integral_map_of_stronglyMeasurable (μ := μ) hmeas hm).symm.trans
    (congrArg (fun ν => ∫ g, H g ∂ν) hmap)

private theorem rootWeight_integral {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) :
    (∫ g, rootWeight R g ∂stdGaussian (EuclideanSpace ℝ (Edge m))) = rootNormalizer R := by
  unfold rootWeight rootNormalizer
  refine integral_stdGaussian_couplings (m := m)
    (fun g => Real.exp (R.s * rowPotential R g 0 0)) ?_
  apply Measurable.stronglyMeasurable
  apply Measurable.exp
  apply Measurable.const_mul
  exact (Marked.measurable_rowPotential R hc).comp (f := fun g : Couplings m =>
    (g, (0 : Level), (0 : Fin m → ℝ))) (measurable_id.prodMk measurable_const)

set_option maxHeartbeats 1200000 in
private theorem rowTestValue_eq_root_integral (D : Trial) (R : CascadeRow ((D.N - 1) + 2))
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (hR : AdmissibleRow R)
    [IsFiniteMeasure (rawLaw R G.level G.tree)] :
    rowTestValue D R G P =
      (∫ g, weightedTreeTest D R G P g ∂stdGaussian _) / (∫ g, rootWeight R g ∂stdGaussian _) := by
  classical
  let m := (D.N - 1) + 2
  let F := readTreeTest D G P
  have hF : Measurable F := measurable_readTreeTest D G P
  let C := ∑ s : Fin k → SourceSpin D, |P s|
  have hBound (y : RowRecords m G.tree) : ‖F y‖ ≤ C :=
    Finset.single_le_sum (fun s _ => abs_nonneg (P s)) (Finset.mem_univ (fun i => spinAt (G.labels i) y))
  have hInt : Integrable (F ∘ Prod.snd) (rawLaw R G.level G.tree) :=
    Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable C (.of_forall fun z => hBound z.2)
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (Marked.rootTilt m R hR)
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU : Measurable (fun g : Couplings m => rowPotential R g 0 0) :=
    (Marked.measurable_rowPotential R hc).comp
      (measurable_id.prodMk (measurable_const : Measurable (fun _ : Couplings m => ((0 : Level), (0 : Fin m → ℝ)))))
  let H : Couplings m → ℝ := fun g => ∫ y, F y ∂treeContinuation R g G.level G.tree 0
  have hH : StronglyMeasurable H := integral_continuation_measurable R G.level G.tree hc F hF
  have hW : Measurable (fun g : Couplings m => Real.exp (R.s * rowPotential R g 0 0)) :=
    (hU.const_mul R.s).exp
  let N : Couplings m → ℝ := fun g => Real.exp (R.s * rowPotential R g 0 0) * H g
  have hN : StronglyMeasurable N := hW.stronglyMeasurable.mul hH
  change (∫ z, (F ∘ Prod.snd) z ∂rawLaw R G.level G.tree) = _
  rw [rawLaw_integral_records R G.level G.tree hc F hInt, rootWeight_integral R hc]
  change (∫ g, H g ∂(couplingLaw m).tilted (fun g => R.s * rowPotential R g 0 0)) = _
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  change (∫ g, N g / rootNormalizer R ∂couplingLaw m) = _
  rw [integral_div]
  exact congrArg (fun v => v / rootNormalizer R) (integral_stdGaussian_couplings N hN).symm

set_option maxHeartbeats 800000 in
private theorem rowTestValue_eq_selected_heat (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hR : AdmissibleRow (incidentOnlyRow D ζ color x))
    [IsFiniteMeasure (rawLaw (incidentOnlyRow D ζ color x) G.level G.tree)] :
    rowTestValue D (incidentOnlyRow D ζ color x) G P =
      gaussianSelectedSpatialHeat (incidentMask D color) (weightedTreeTest D (incidentOnlyRow D ζ color 1) G P) x /
      gaussianSelectedSpatialHeat (incidentMask D color) (rootWeight (incidentOnlyRow D ζ color 1)) x := by
  let R := incidentOnlyRow D ζ color x
  let S := incidentOnlyRow D ζ color 1
  let f := gaussianSelectedScale (incidentMask D color) x
  have hE (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2))) :
      rowEnergy R (WithLp.ofLp g) = rowEnergy S (WithLp.ofLp (f g)) :=
    funext fun y => funext fun σ => incident_energy_scale D ζ color hx g y σ
  have hW (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2))) :
      rootWeight R g = rootWeight S (f g) :=
    congrArg (fun U : Level → (Fin ((D.N - 1) + 2) → ℝ) → ℝ => Real.exp (D.s * U 0 0)) <|
      rowPotential_eq_of_terminalEnergy rfl rfl (hE g)
  have hN (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2))) :
      weightedTreeTest D R G P g = weightedTreeTest D S G P (f g) := by
    have hT : treeContinuation R (WithLp.ofLp g) G.level G.tree 0 =
        treeContinuation S (WithLp.ofLp (f g)) G.level G.tree 0 :=
      congrFun (continuation_eq_of_terminalEnergy (R := R) (S := S) rfl rfl rfl (hE g) G.level G.tree) 0
    exact congrArg₂ (fun v μ => v * ∫ y, readTreeTest D G P y ∂μ) (hW g) hT
  rw [rowTestValue_eq_root_integral D R G P hR]
  simp only [gaussianSelectedSpatialHeat, hN, hW, f, S]

set_option maxHeartbeats 800000 in
private theorem rootNormalizer_eq_selected_heat (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hc : ∀ i, Measurable ((incidentOnlyRow D ζ color x).clock i)) :
    gaussianSelectedSpatialHeat (incidentMask D color) (rootWeight (incidentOnlyRow D ζ color 1)) x =
      rootNormalizer (incidentOnlyRow D ζ color x) := by
  let R := incidentOnlyRow D ζ color x
  let S := incidentOnlyRow D ζ color 1
  let f := gaussianSelectedScale (incidentMask D color) x
  have hW (g : EuclideanSpace ℝ (Edge ((D.N - 1) + 2))) :
      rootWeight S (f g) = rootWeight R g := by
    have hE : rowEnergy R (WithLp.ofLp g) = rowEnergy S (WithLp.ofLp (f g)) :=
      funext fun y => funext fun σ => incident_energy_scale D ζ color hx g y σ
    exact congrArg (fun U : Level → (Fin ((D.N - 1) + 2) → ℝ) → ℝ => Real.exp (D.s * U 0 0))
      (rowPotential_eq_of_terminalEnergy (R := R) (S := S) rfl rfl hE).symm
  exact (integral_congr_ae (.of_forall hW)).trans (rootWeight_integral R hc)

section DyadicSpatialEnergy
open SpinGlass.AT

private def gridMark (a : Level) (n j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (n : ℝ))

private def gridMass {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ) : ℝ :=
  Paper.parisiCDF R.μ (gridMark a n (j + 1) : ℝ)

private def finiteStateKick {m : ℕ} (v : Fin m → ℝ≥0) :
    FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m) :=
  ∑ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (WithLp.toLp 2 fun σ : Configuration m => Real.sqrt (v i : ℝ) * Paper.spinSign (σ i))

private theorem finiteStateKick_apply {m : ℕ} (v : Fin m → ℝ≥0) (w : Field m)
    (σ : Configuration m) :
    finiteStateKick v w σ = ∑ i, Real.sqrt (v i : ℝ) * w i * Paper.spinSign (σ i) := by
  simp only [finiteStateKick, sum_apply, ContinuousLinearMap.smulRight_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) σ) (∑ i : Fin m, (EuclideanSpace.proj i) w •
    (WithLp.toLp 2 fun τ : Configuration m => Real.sqrt (v i : ℝ) * Paper.spinSign (τ i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (Real.sqrt (v i : ℝ) * Paper.spinSign (σ i)) = _
  ring

private def gridKick {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ) :
    FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m) :=
  finiteStateKick fun i => (R.clock i (gridMark a n j) - R.clock i (gridMark a n (j + 1))).toNNReal

private theorem brownian_to_gaussian {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      (stdGaussian (Field m)).map (fun w i => Real.sqrt (v i : ℝ) * w i) := by
  let B := fun i : Fin m => Paper.canonicalBrownian (v i)
  let G := fun i : Fin m => fun x : ℝ => Real.sqrt (v i : ℝ) * x
  have hB (i : Fin m) : (Paper.canonicalBrownianMeasure.map (B i)) = gaussianReal 0 (v i) := by
    simpa [B] using (FRSB.hasLaw_scaledBrownian 1 (v i)).map_eq
  have hG (i : Fin m) : (gaussianReal 0 1).map (G i) = gaussianReal 0 (v i) := by
    exact ColeHopfFoundation.ProbabilityTheory.gaussianReal_map_sqrt_mul (v i)
  change (Measure.pi (fun _ : Fin m => Paper.canonicalBrownianMeasure)).map
      (fun w i => B i (w i)) = (stdGaussian (Field m)).map (fun w i => G i (w i))
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable),
    ← map_pi_eq_stdGaussian, Measure.map_map (by unfold G; fun_prop) (by fun_prop)]
  change (Measure.pi (fun i => Paper.canonicalBrownianMeasure.map (B i))) =
    (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (fun w i => G i (w i))
  rw [Measure.pi_map_pi (f := G) (fun i => (measurable_const.mul measurable_id :
      Measurable (G i)).aemeasurable)]
  simp only [hB, hG]

private theorem gridPotential_eq_finiteCascade {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x =
      finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0)
        (gridMass R a n) (gridKick R a n) j (WithLp.toLp 2 (rowEnergy R g x)) := by
  induction j generalizing x with
  | zero =>
      simp [gridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
        SpinGlass.AT.gtStateLogPartition, SpinGlass.AT.gtStatePartition]
  | succ j ih =>
      let l := gridMark a n (j + 1)
      let r := gridMark a n j
      let v := fun i => (R.clock i r - R.clock i l).toNNReal
      let P := finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0)
        (gridMass R a n) (gridKick R a n) j
      let Y := fun y : Fin m → ℝ => WithLp.toLp 2 (rowEnergy R g (fun i => x i + y i))
      have hY : Continuous Y := by
        apply (PiLp.continuous_toLp 2 _).comp
        unfold rowEnergy
        fun_prop
      have hP : Continuous P :=
        (contDiff_finiteStateGaussianTerminalCascade _ _
          (fun i => Paper.parisiCDF_nonneg R.μ _) _ j).continuous
      have henergy (w : Field m) :
          Y (fun i => Real.sqrt (v i : ℝ) * w i) =
            WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w := by
        ext σ
        simp only [Y, PiLp.add_apply, gridKick, l, r, v,
          finiteStateKick_apply, rowEnergy, add_mul, Finset.sum_add_distrib]
        ring
      have hint (F : FiniteStateField (Configuration m) → ℝ) (hF : Continuous F) :
          (∫ w, F (WithLp.toLp 2 (rowEnergy R g (edgeField R l x w r))) ∂vectorBrownianMeasure m) =
            ∫ w : Field m, F (WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w)
              ∂stdGaussian (Field m) := by
        let b := fun (w : VectorBrownianSample m) i => Paper.canonicalBrownian (v i) (w i)
        let z := fun (w : Field m) i => Real.sqrt (v i : ℝ) * w i
        have hb : Measurable b := Measurable.of_eval fun i =>
          (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)
        have hz : Measurable z := by unfold z; fun_prop
        have hF' : StronglyMeasurable (F ∘ Y) := (hF.comp hY).stronglyMeasurable
        change (∫ w, (F ∘ Y) (b w) ∂vectorBrownianMeasure m) = _
        rw [← integral_map_of_stronglyMeasurable hb hF', brownian_to_gaussian,
          integral_map_of_stronglyMeasurable hz hF']
        simp_rw [Function.comp_apply, z, henergy]
      rw [gridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]
      simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage]
      let p := gridMass R a n j
      let left := fun w => gridPotential R g a n j (edgeField R l x w r)
      let right := fun w : Field m => P (WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w)
      change (if p = 0 then ∫ w, left w ∂vectorBrownianMeasure m else
        Real.log (∫ w, Real.exp (p * left w) ∂vectorBrownianMeasure m) / p) =
        if p = 0 then ∫ w, right w ∂stdGaussian (Field m) else
          Real.log (∫ w, Real.exp (p * right w) ∂stdGaussian (Field m)) / p
      dsimp only [left, right]
      simp_rw [ih]
      split_ifs
      · exact hint P hP
      · rw [hint (fun y => Real.exp (p * P y)) (by fun_prop)]

private theorem gridMark_antitone (a : Level) (n : ℕ) : Antitone (gridMark a n) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg n)) 1

private theorem gridMark_double (a : Level) (n j : ℕ) :
    gridMark a (2 * n) (2 * j) = gridMark a n j := by
  unfold gridMark
  congr 1
  push_cast
  rw [show (1 - (a : ℝ)) * (2 * (j : ℝ)) = 2 * ((1 - (a : ℝ)) * (j : ℝ)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem gridMass_antitone {m : ℕ} (R : CascadeRow m) (a : Level) (n : ℕ) :
    Antitone (gridMass R a n) :=
  fun _ _ hij => Paper.parisiCDF_monotone R.μ (gridMark_antitone a n (Nat.succ_le_succ hij))

private theorem finiteStateKick_covariance {m : ℕ} (v : Fin m → ℝ≥0)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (finiteStateKick v) σ τ =
      ∑ i, (v i : ℝ) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  have happ (i : Fin m) (η : Configuration m) :
      finiteStateKick v (EuclideanSpace.single i 1) η =
        Real.sqrt (v i : ℝ) * Paper.spinSign (η i) := by
    rw [finiteStateKick_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  simp only [finiteStateSpectralCovariance, happ]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = Real.sqrt (v i : ℝ) ^ 2 * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt (v i).coe_nonneg]

private theorem gridKick_double_covariance {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (n j : ℕ) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (gridKick R a n j) σ τ =
      finiteStateSpectralCovariance (gridKick R a (2 * n) (2 * j + 1)) σ τ +
        finiteStateSpectralCovariance (gridKick R a (2 * n) (2 * j)) σ τ := by
  have hs (k i : ℕ) (p : Fin m) :
      0 ≤ R.clock p (gridMark a k i) - R.clock p (gridMark a k (i + 1)) :=
    sub_nonneg.mpr (hR p (gridMark_antitone a k (Nat.le_succ i)))
  simp only [gridKick, finiteStateKick_covariance, Real.coe_toNNReal _ (hs _ _ _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, gridMark_double, gridMark_double]
  ring

private def gridEnergyPotential {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ)
    (mass : ℕ → ℝ) : FiniteStateField (Configuration m) → ℝ :=
  finiteStateGaussianTerminalCascade (fun _ => 0) mass (gridKick R a n) j

private theorem gridEnergyPotential_succ {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ)
    (mass : ℕ → ℝ) :
    gridEnergyPotential R a n (j + 1) mass =
      finiteStateGaussianStep (mass j) (gridKick R a n j) (gridEnergyPotential R a n j mass) := rfl

private theorem nat_double_div (j : ℕ) :
    2 * (j + 1) = (2 * j + 1) + 1 ∧ (2 * j + 1) / 2 = j ∧ (2 * j) / 2 = j := by
  omega

private theorem cascade_zero {m : ℕ}
    (L₂ L₁ : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (b₂ b₁ : ℕ → ℝ) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) b₂ L₂ 0 =
      finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) b₁ L₁ 0 :=
  rfl

private theorem cascade_succ {m : ℕ}
    (L : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (mass : ℕ → ℝ) (j : ℕ) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) mass L (j + 1) =
      finiteStateGaussianStep (mass j) (L j)
        (finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) mass L j) :=
  rfl

private theorem cascade_double_step {m : ℕ} (p : ℝ)
    (L₁ L₂ L : FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (hcov : ∀ σ τ : Configuration m,
      finiteStateSpectralCovariance L σ τ =
        finiteStateSpectralCovariance L₁ σ τ + finiteStateSpectralCovariance L₂ σ τ)
    (F G : FiniteStateField (Configuration m) → ℝ)
    (hF : LipschitzWith 1 F) (hFG : F = G) :
    finiteStateGaussianStep p L₁ (finiteStateGaussianStep p L₂ F) =
      finiteStateGaussianStep p L G := by
  funext H
  rw [finiteStateGaussianStep_convolution_of_covariance _ _ _ L hcov _ hF H, hFG]

private theorem cascade_double {m : ℕ}
    (L₂ L₁ : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (hcov : ∀ j (σ τ : Configuration m),
      finiteStateSpectralCovariance (L₁ j) σ τ =
        finiteStateSpectralCovariance (L₂ (2 * j + 1)) σ τ +
          finiteStateSpectralCovariance (L₂ (2 * j)) σ τ)
    (j : ℕ) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) (fun k => b (k / 2)) L₂ (2 * j) =
      finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ)) b L₁ j := by
  induction j with
  | zero =>
      rw [Nat.mul_zero]
      exact cascade_zero L₂ L₁ (fun k => b (k / 2)) b
  | succ j ih =>
      obtain ⟨h2, hd1, hd0⟩ := nat_double_div j
      rw [h2, cascade_succ, cascade_succ, cascade_succ, hd1, hd0]
      have hF : LipschitzWith 1
          (finiteStateGaussianTerminalCascade (fun _ : Configuration m => (0 : ℝ))
            (fun k => b (k / 2)) L₂ (2 * j)) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ (fun k => hb (k / 2)) _ _
      exact cascade_double_step (b j) (L₂ (2 * j + 1)) (L₂ (2 * j)) (L₁ j) (hcov j) _ _ hF ih

private theorem gridEnergyPotential_double {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (n j : ℕ) (b : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k) :
    gridEnergyPotential R a (2 * n) (2 * j) (fun k => b (k / 2)) =
      gridEnergyPotential R a n j b :=
  cascade_double (gridKick R a (2 * n)) (gridKick R a n)
    (fun k => gridKick_double_covariance R hR a n k) j b hb

private theorem gaussianStep_mass_mono {m : ℕ}
    (L : FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hS : ContDiff ℝ 1 F)
    (H : FiniteStateField (Configuration m)) :
    MonotoneOn (fun p : ℝ => finiteStateGaussianStep p L F H) (Ici 0) := by
  have h (p : ℝ) : finiteStateGaussianStep p L F H =
      vectorColeHopfStep 1 p (fun z => F (H + L z)) 0 := by
    simp [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, vectorColeHopfStep,
      vectorStepPartition, fieldShift]
  simp_rw [h]
  have hl := QuantitativeFollowup.lipschitz_gaussianShift_input F 1 hF L H
  have hs : ContDiff ℝ 1 (fun z => F (H + L z)) :=
    hS.comp (contDiff_const.add L.contDiff)
  have hd := differentiable_vectorColeHopfStep_mass _ _ hl 1 0
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn
  intro p hp
  apply (vectorColeHopfStep_mass_deriv_bounds_nonneg _ _ hl hs 1 0 _).1
  exact interior_subset hp

private theorem gridEnergyPotential_mass_mono {m : ℕ} (R : CascadeRow m)
    (a : Level) (n j : ℕ) (b c : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (hbc : b ≤ c)
    (H : FiniteStateField (Configuration m)) :
    gridEnergyPotential R a n j b H ≤ gridEnergyPotential R a n j c H := by
  have hc (k : ℕ) : 0 ≤ c k := (hb k).trans (hbc k)
  induction j generalizing H with
  | zero => rfl
  | succ j ih =>
      rw [gridEnergyPotential_succ, gridEnergyPotential_succ]
      have hbLip : LipschitzWith 1 (gridEnergyPotential R a n j b) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ hb _ _
      have hcLip : LipschitzWith 1 (gridEnergyPotential R a n j c) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ hc _ _
      have hs : ContDiff ℝ 1 (gridEnergyPotential R a n j c) :=
        (contDiff_finiteStateGaussianTerminalCascade _ _ hc _ _).of_le (by simp)
      exact (finiteStateGaussianStep_mono _ (hb j) _ _ _ hbLip hcLip ih H).trans
        (gaussianStep_mass_mono _ _ hcLip hs H (hb j) (hc j) (hbc j))

private def dyadicEnergyPotential {m : ℕ} (R : CascadeRow m) (a : Level) (k : ℕ) :
    FiniteStateField (Configuration m) → ℝ :=
  gridEnergyPotential R a (2 ^ k) (2 ^ k) (gridMass R a (2 ^ k))

private theorem dyadicEnergyPotential_mono {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    Monotone (fun k => dyadicEnergyPotential R a k H) := by
  apply monotone_nat_of_le_succ
  intro k
  let n := 2 ^ k
  change gridEnergyPotential R a n n (gridMass R a n) H ≤
    gridEnergyPotential R a (2 ^ (k + 1)) (2 ^ (k + 1)) (gridMass R a (2 ^ (k + 1))) H
  rw [pow_succ', ← gridEnergyPotential_double R hR a n n (gridMass R a n)
    (fun _ => Paper.parisiCDF_nonneg R.μ _)]
  apply gridEnergyPotential_mass_mono
  · exact fun _ => Paper.parisiCDF_nonneg R.μ _
  · intro j
    have h : gridMass R a n (j / 2) = gridMass R a (2 * n) (2 * (j / 2) + 1) := by
      simp only [gridMass, show 2 * (j / 2) + 1 + 1 = 2 * (j / 2 + 1) by omega, gridMark_double]
    change gridMass R a n (j / 2) ≤ gridMass R a (2 * n) j
    rw [h]
    exact gridMass_antitone R a (2 * n) (by omega)

private theorem dyadicEnergyPotential_bounded {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    BddAbove (range fun k => dyadicEnergyPotential R a k H) := by
  have hconst (k : ℕ) :
      gridEnergyPotential R a (2 ^ k) (2 ^ k) (fun _ => 1) =
        gridEnergyPotential R a 1 1 (fun _ => 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', ← ih]
        exact gridEnergyPotential_double R hR a (2 ^ k) (2 ^ k) (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨gridEnergyPotential R a 1 1 (fun _ => 1) H, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← hconst k]
  exact gridEnergyPotential_mass_mono R a _ _ _ _
    (fun _ => Paper.parisiCDF_nonneg R.μ _) (fun _ => Paper.parisiCDF_le_one R.μ _) H

private def energyPotential {m : ℕ} (R : CascadeRow m) (a : Level)
    (H : FiniteStateField (Configuration m)) :=
  limUnder atTop (fun k => dyadicEnergyPotential R a k H)

private theorem dyadicEnergyPotential_tendsto {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    Tendsto (fun k => dyadicEnergyPotential R a k H) atTop (𝓝 (energyPotential R a H)) := by
  exact tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup
    (dyadicEnergyPotential_mono R hR a H) (dyadicEnergyPotential_bounded R hR a H)⟩

private theorem rowPotential_eq_energyPotential {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    rowPotential R g a x = energyPotential R a (WithLp.toLp 2 (rowEnergy R g x)) := by
  simp_rw [rowPotential, gridPotential_eq_finiteCascade, energyPotential, dyadicEnergyPotential,
    gridEnergyPotential]

private theorem contDiff_two_of_jet_bounds
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : ℕ → E → ℝ) (U : E → ℝ) (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hs : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f k))
    (hLip : ∀ k, LipschitzWith 1 (f k))
    (hb : ∀ r, 1 ≤ r → ∀ k x, ‖iteratedFDeriv ℝ r (f k) x‖ ≤ C r)
    (ht : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (U x))) :
    ContDiff ℝ 2 U ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (f k)) (fderiv ℝ U) atTop ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (fderiv ℝ (f k)))
        (fderiv ℝ (fderiv ℝ U)) atTop := by
  have hfd (k : ℕ) : Differentiable ℝ (f k) := (hs k).differentiable (by simp)
  have hLip' (k : ℕ) : LipschitzWith (C 2).toNNReal (fderiv ℝ (f k)) :=
    lipschitz_fderiv_of_secondJet_bound _ (hs k) _ (hC 2) (hb 2 (by decide) k)
  obtain ⟨G, hG, hD, _, hU⟩ := QuantitativeFollowup.exists_local_derivative_limit_of_pointwise
    f U hfd 1 (C 2).toNNReal hLip hLip' ht
  have hG_eq : G = fderiv ℝ U := funext fun x => (hD x).fderiv.symm
  rw [hG_eq] at hG
  have hs' (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (f k)) :=
    (hs k).fderiv_right (by simp)
  have hLip'' (k : ℕ) : LipschitzWith (C 3).toNNReal (fderiv ℝ (fderiv ℝ (f k))) :=
    lipschitz_fderiv_of_secondJet_bound _ (hs' k) _ (hC 3) (fun x => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb 3 (by decide) k x)
  obtain ⟨G₂, hG₂, hD₂, _, hU'⟩ := QuantitativeFollowup.exists_local_derivative_limit_of_pointwise
    (fun k => fderiv ℝ (f k)) (fderiv ℝ U)
    (fun k => (hs' k).differentiable (by simp)) (C 2).toNNReal (C 3).toNNReal hLip' hLip''
    (fun _ => (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ _))
  have hG₂_eq : G₂ = fderiv ℝ (fderiv ℝ U) := funext fun x => (hD₂ x).fderiv.symm
  rw [hG₂_eq] at hG₂
  refine ⟨?_, hG, hG₂⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨hU.differentiable_one, by simp, hU'⟩

private theorem energyPotential_derivatives {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) :
    ContDiff ℝ 2 (energyPotential R a) ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (dyadicEnergyPotential R a k))
        (fderiv ℝ (energyPotential R a)) atTop ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (fderiv ℝ (dyadicEnergyPotential R a k)))
        (fderiv ℝ (fderiv ℝ (energyPotential R a))) atTop :=
  contDiff_two_of_jet_bounds (dyadicEnergyPotential R a) (energyPotential R a)
    (finiteStateSpatialJetBound (Configuration m) m)
    (finiteStateSpatialJetBound_nonneg _ _)
    (fun k => contDiff_finiteStateGaussianTerminalCascade _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _)
    (fun k => finiteStateGaussianTerminalCascade_lipschitz _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _)
    (fun r hr k x => norm_finiteStateCascade_jet_le_uniform _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) (Paper.parisiCDF_le_one R.μ _)
      (gridMass_antitone R a _) _ _ r hr x)
    (dyadicEnergyPotential_tendsto R hR a)

private theorem energyPotential_lipschitz_jets {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (a : Level) :
    LipschitzWith 1 (energyPotential R a) ∧
      ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (energyPotential R a)) := by
  let f := dyadicEnergyPotential R a
  let C := finiteStateSpatialJetBound (Configuration m) m 2
  have hC : 0 ≤ C := finiteStateSpatialJetBound_nonneg _ _ _
  have hL (k : ℕ) : LipschitzWith 1 (f k) :=
    finiteStateGaussianTerminalCascade_lipschitz _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _
  have hL' (k : ℕ) : LipschitzWith C.toNNReal (fderiv ℝ (f k)) := by
    apply lipschitz_fderiv_of_secondJet_bound _ (contDiff_finiteStateGaussianTerminalCascade
      _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _) _ hC
    exact fun x => norm_finiteStateCascade_jet_le_uniform _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) (Paper.parisiCDF_le_one R.μ _)
      (gridMass_antitone R a _) _ _ 2 (by decide) x
  have hconv := dyadicEnergyPotential_tendsto R hc a
  have hconv' (y : FiniteStateField (Configuration m)) :
      Tendsto (fun k => fderiv ℝ (f k) y) atTop (𝓝 (fderiv ℝ (energyPotential R a) y)) :=
    (tendstoLocallyUniformlyOn_univ.mpr (energyPotential_derivatives R hc a).2.1).tendsto_at (mem_univ y)
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_, C.toNNReal,
    lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  · exact le_of_tendsto ((hconv x).dist (hconv y)) (.of_forall fun k => (hL k).dist_le_mul x y)
  · exact le_of_tendsto ((hconv' x).dist (hconv' y)) (.of_forall fun k => (hL' k).dist_le_mul x y)

private def bondEnergyLinear {m : ℕ} (R : CascadeRow m) :
    EuclideanSpace ℝ (Edge m) →L[ℝ] FiniteStateField (Configuration m) :=
  ∑ e, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight
    (WithLp.toLp 2 fun σ : Configuration m =>
      Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))

private theorem energyAffine {m : ℕ} (R : CascadeRow m) (x : Fin m → ℝ)
    (g : EuclideanSpace ℝ (Edge m)) :
    WithLp.toLp 2 (rowEnergy R (WithLp.ofLp g) x) =
      WithLp.toLp 2 (rowEnergy R 0 x) + bondEnergyLinear R g := by
  ext σ
  simp only [PiLp.add_apply, rowEnergy, bondEnergyLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply, Pi.zero_apply, mul_zero, zero_add]
  change _ = _ + (EuclideanSpace.proj (𝕜 := ℝ) σ) (∑ e : Edge m, g e •
    (WithLp.toLp 2 fun τ : Configuration m => Real.sqrt (R.bondVar e) *
      Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2)))
  rw [map_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change (Real.sqrt (R.bondVar e) * g e + R.bondShift e) * _ * _ =
    R.bondShift e * _ * _ + g e * (Real.sqrt (R.bondVar e) * _ * _)
  ring

private theorem logWeight_lipschitz_jets {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (a : Level) (x : Fin m → ℝ) :
    let U := fun g : EuclideanSpace ℝ (Edge m) => R.s * rowPotential R (WithLp.ofLp g) a x
    ContDiff ℝ 2 U ∧ ∃ M K : ℝ≥0, LipschitzWith M U ∧ LipschitzWith K (fderiv ℝ U) := by
  intro U
  let L := bondEnergyLinear R
  let H := WithLp.toLp 2 (rowEnergy R 0 x)
  let ψ := fun g => H + L g
  let V := energyPotential R a
  let S := R.s • ContinuousLinearMap.id ℝ ℝ
  have he : U = S ∘ V ∘ ψ := by
    funext g
    simp only [U, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, rowPotential_eq_energyPotential, energyAffine, V, S, ψ, L, H]
  rw [he]
  have hV : ContDiff ℝ 2 V := (energyPotential_derivatives R hc a).1
  obtain ⟨hLip, K, hGrad⟩ := energyPotential_lipschitz_jets R hc a
  have hψ : LipschitzWith ‖L‖₊ ψ := lipschitzWith_iff_norm_sub_le.mpr fun g h => by
    simpa only [ψ, add_sub_add_left_eq_sub] using L.lipschitzWith.norm_sub_le g h
  let A := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Edge m))
    (FiniteStateField (Configuration m)) ℝ).flip L
  let B := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Edge m)) ℝ ℝ) S
  have hd : fderiv ℝ (S ∘ V ∘ ψ) = fun g => B (A (fderiv ℝ V (ψ g))) := by
    funext g
    have hψg : HasFDerivAt ψ L g := L.hasFDerivAt.const_add H
    exact ((S.hasFDerivAt.comp g ((hV.differentiable (by norm_num) _).hasFDerivAt.comp g hψg))).fderiv
  refine ⟨S.contDiff.comp (hV.comp (contDiff_const.add L.contDiff)), _, ‖B‖₊ * (‖A‖₊ * (K * ‖L‖₊)),
    S.lipschitzWith.comp (hLip.comp hψ), ?_⟩
  rw [hd]
  exact B.lipschitzWith.comp (A.lipschitzWith.comp (hGrad.comp hψ))

end DyadicSpatialEnergy

@[expose] public def gaussianHeatTrace {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Bool)
    (F : EuclideanSpace ℝ ι → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ ι, ∑ i, if p i then
      fderiv ℝ (fderiv ℝ F) (gaussianSelectedScale p x z)
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i) else 0
      ∂stdGaussian (EuclideanSpace ℝ ι)

public structure GaussianHeatBounds {ι : Type} [Fintype ι] (F : EuclideanSpace ℝ ι → ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  growth : ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
    (∀ y, ‖F y‖ ≤ B * Real.exp (K * ‖y‖)) ∧
    (∀ y, ‖fderiv ℝ F y‖ ≤ B * Real.exp (K * ‖y‖)) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ B * Real.exp (K * ‖y‖))

private theorem gaussianHeatBounds_exp {ι : Type} [Fintype ι]
    (U : EuclideanSpace ℝ ι → ℝ) (hU : ContDiff ℝ 2 U)
    {M C : ℝ≥0} (hM : LipschitzWith M U) (hC : LipschitzWith C (fderiv ℝ U)) :
    GaussianHeatBounds (fun y => Real.exp (U y)) := by
  let K : ℝ := 1 + M + C
  let A := ∑ j ∈ Finset.range 3, exponentialObservableJetCoefficient j K
  have hK₁ : 1 ≤ K := by dsimp only [K]; linarith [M.coe_nonneg, C.coe_nonneg]
  have hK : 0 ≤ K := zero_le_one.trans hK₁
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => exponentialObservableJetCoefficient_nonneg j K hK
  have hG (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) (y : EuclideanSpace ℝ ι) :
      ‖iteratedFDeriv ℝ j U y‖ ≤ K ^ j := by
    interval_cases j
    · rw [norm_iteratedFDeriv_one, pow_one]
      exact (norm_fderiv_le_of_lipschitz ℝ hM).trans (by dsimp only [K]; linarith [C.coe_nonneg])
    · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      have hc : (C : ℝ) ≤ K := by dsimp only [K]; linarith [M.coe_nonneg]
      exact (norm_fderiv_le_of_lipschitz ℝ hC).trans <| hc.trans (by nlinarith)
  have hv (j : ℕ) (hj : j ≤ 2) (y : EuclideanSpace ℝ ι) :
      ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ ι => (1 : ℝ)) y‖ ≤ (1 : ℝ) * K ^ j := by
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, one_mul]; exact pow_nonneg hK _
  have hExp (y : EuclideanSpace ℝ ι) : Real.exp (U y) ≤ Real.exp (U 0) * Real.exp (K * ‖y‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := hM.norm_sub_le y 0
    simp only [sub_zero, Real.norm_eq_abs] at h
    have hMK : (M : ℝ) ≤ K := by dsimp only [K]; linarith [C.coe_nonneg]
    linarith [(le_abs_self (U y - U 0)).trans h, mul_le_mul_of_nonneg_right hMK (norm_nonneg y)]
  have hb (j : ℕ) (hj : j ≤ 2) (y : EuclideanSpace ℝ ι) :
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (U y)) y‖ ≤ (A * Real.exp (U 0)) * Real.exp (K * ‖y‖) := by
    have hjA : exponentialObservableJetCoefficient j K ≤ A :=
      Finset.single_le_sum (fun i _ => exponentialObservableJetCoefficient_nonneg i K hK)
        (Finset.mem_range.mpr (by omega : j < 3))
    have h := norm_iteratedFDeriv_exp_smul_observable_le 2 j U (fun _ => (1 : ℝ))
      hU contDiff_const hj K 1 hK zero_le_one hG hv y
    simp only [smul_eq_mul, mul_one] at h
    exact h.trans ((mul_le_mul hjA (hExp y) (Real.exp_pos _).le hA).trans_eq (by ring))
  refine ⟨hU.exp, A * Real.exp (U 0), K, by positivity, hK, ?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using hb 1 (by decide)
  · simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using hb 2 le_rfl

private theorem rootWeight_heatBounds {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) : GaussianHeatBounds (rootWeight R) := by
  obtain ⟨h, M, C, hM, hC⟩ := logWeight_lipschitz_jets R hR 0 0
  exact gaussianHeatBounds_exp _ h hM hC

private theorem hasDerivWithinAt_selected_heat {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Bool) (F : EuclideanSpace ℝ ι → ℝ) (hF : GaussianHeatBounds F)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (gaussianSelectedSpatialHeat p F) (gaussianHeatTrace p F x) (Icc 0 1) x := by
  obtain ⟨hSmooth, B, K, hB, hK, h₀, h₁, h₂⟩ := hF
  rcases hx.1.eq_or_lt with h | h
  · subst x
    let V : ℝ × EuclideanSpace ℝ ι → ℝ := fun z => F z.2
    have hH : Continuous (fderiv ℝ (fderiv ℝ F)) :=
      (hSmooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    have hd := hasDerivWithinAt_gaussianSelected_moving_heat_zero p V (-1) 1 0 0
      B K (by norm_num [mem_Ioo]) hB hK
      (fun _ _ => hSmooth)
      (fun i _ => (((hH.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const).continuousOn)
      (fun _ _ => h₀) (fun _ _ => h₁) (fun _ _ => h₂)
    have hd' : HasDerivWithinAt (fun v => ∫ z : EuclideanSpace ℝ ι,
        (F (gaussianSelectedScale p v z) - F (gaussianSelectedScale p 0 z))
        ∂stdGaussian (EuclideanSpace ℝ ι)) (gaussianHeatTrace p F 0) (Ici (0 : ℝ)) 0 := hd
    have hint (u : ℝ) : Integrable (fun z => F (gaussianSelectedScale p u z)) (stdGaussian _) := by
      apply OverlapPaper.integrable_gaussian_exponential_bound _ _
        (hSmooth.continuous.comp (gaussianSelectedScale p u).continuous).measurable
        B (K * ((Fintype.card ι : ℝ) * (1 + Real.sqrt u))) hB
      intro z
      refine (h₀ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_gaussianSelectedScale_le p u u le_rfl z) hK
    refine ((hd'.add_const (gaussianSelectedSpatialHeat p F 0)).mono (Icc_subset_Ici_self)).congr_of_mem ?_ hx
    intro u _
    rw [integral_sub (hint u) (hint 0), gaussianSelectedSpatialHeat]
    change (∫ z, F (gaussianSelectedScale p u z) ∂stdGaussian _) =
      (∫ z, F (gaussianSelectedScale p u z) ∂stdGaussian _) -
        (∫ z, F (gaussianSelectedScale p 0 z) ∂stdGaussian _) +
        (∫ z, F (gaussianSelectedScale p 0 z) ∂stdGaussian _)
    exact (sub_add_cancel _ _).symm
  · exact (hasDerivAt_gaussianSelectedSpatialHeat p F hSmooth B K hB hK h₀ h₁ h₂ x h).hasDerivWithinAt

public theorem incident_root_normalizer_heat (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hc : ∀ i, Monotone ((twoProbeRow D ζ).clock i)) :
    HasDerivWithinAt (fun x => rootNormalizer (incidentOnlyRow D ζ color x))
      (gaussianHeatTrace (incidentMask D color) (rootWeight (incidentOnlyRow D ζ color 1)) (ζ color : ℝ))
      (Icc 0 1) (ζ color : ℝ) := by
  have hx : (ζ color : ℝ) ∈ Icc 0 1 := (ζ color).property
  refine (hasDerivWithinAt_selected_heat (incidentMask D color) _
    (rootWeight_heatBounds (incidentOnlyRow D ζ color 1) hc) hx).congr_of_mem ?_ hx
  intro x hx'
  exact (rootNormalizer_eq_selected_heat D ζ color hx' (fun i => (hc i).measurable)).symm

set_option maxHeartbeats 850000 in
private theorem incident_tree_heat_of_spatial (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (hrow : ∀ x ∈ Icc (0 : ℝ) 1, AdmissibleRow (incidentOnlyRow D ζ color x))
    (hfinite : ∀ x ∈ Icc (0 : ℝ) 1, IsFiniteMeasure
      (rawLaw (incidentOnlyRow D ζ color x) G.level G.tree))
    (hN : GaussianHeatBounds (weightedTreeTest D (incidentOnlyRow D ζ color 1) G P)) :
    let p := incidentMask D color
    let N := weightedTreeTest D (incidentOnlyRow D ζ color 1) G P
    let Z := rootWeight (incidentOnlyRow D ζ color 1)
    let x₀ : ℝ := ζ color
    HasDerivWithinAt (fun x => rowTestValue D (incidentOnlyRow D ζ color x) G P)
      ((gaussianHeatTrace p N x₀ * gaussianSelectedSpatialHeat p Z x₀ -
        gaussianSelectedSpatialHeat p N x₀ * gaussianHeatTrace p Z x₀) /
        (gaussianSelectedSpatialHeat p Z x₀)^2) (Icc 0 1) x₀ := by
  intro p N Z x₀
  have hx : x₀ ∈ Icc (0 : ℝ) 1 := (ζ color).property
  let R := incidentOnlyRow D ζ color x₀
  have hr : AdmissibleRow R := hrow x₀ hx
  have hZeq : gaussianSelectedSpatialHeat p Z x₀ = rootNormalizer R :=
    rootNormalizer_eq_selected_heat D ζ color hx (fun i => (hr.2.2.2 i).2.1.measurable)
  have hpos : gaussianSelectedSpatialHeat p Z x₀ ≠ 0 :=
    hZeq.symm ▸ (rootNormalizer_pos R (Marked.rootTilt _ R hr)).ne'
  have hr₁ := hrow 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hZ : GaussianHeatBounds Z := rootWeight_heatBounds _ (fun i => (hr₁.2.2.2 i).2.1)
  have hder := (hasDerivWithinAt_selected_heat p N hN hx).div
    (hasDerivWithinAt_selected_heat p Z hZ hx) hpos
  refine hder.congr_of_mem (f₁ := fun x => rowTestValue D (incidentOnlyRow D ζ color x) G P) ?_ hx
  intro x hx'
  have := hfinite x hx'
  exact rowTestValue_eq_selected_heat D ζ color G P hx' (hrow x hx')

private theorem incident_tree_heat_of_trace_match (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (A : AddressedSource D X.history)
    (hrow : ∀ x ∈ Icc (0 : ℝ) 1, AdmissibleRow (incidentOnlyRow D ζ color x))
    (hfinite : ∀ x ∈ Icc (0 : ℝ) 1, IsFiniteMeasure
      (rawLaw (incidentOnlyRow D ζ color x) X.history.original.level X.history.original.tree))
    (hN : GaussianHeatBounds (weightedTreeTest D (incidentOnlyRow D ζ color 1) X.history.original X.test))
    (hmatch :
      let p := incidentMask D color
      let N := weightedTreeTest D (incidentOnlyRow D ζ color 1) X.history.original X.test
      let Z := rootWeight (incidentOnlyRow D ζ color 1)
      let x₀ : ℝ := ζ color
      gaussianHeatTrace p N x₀ =
        (incidentVariance D / 2 * sourceEvaluationFor X A
          (sourcePairTest D color (fun _ => sourceRestOverlap D))
          (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) *
          gaussianSelectedSpatialHeat p Z x₀ + X.value ζ * gaussianHeatTrace p Z x₀) :
    HasDerivWithinAt (fun x => rowTestValue D (incidentOnlyRow D ζ color x) X.history.original X.test)
      (incidentVariance D / 2 * sourceEvaluationFor X A
        (sourcePairTest D color (fun _ => sourceRestOverlap D))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ) := by
  let x₀ : ℝ := ζ color
  let R := incidentOnlyRow D ζ color x₀
  let p := incidentMask D color
  let N := weightedTreeTest D (incidentOnlyRow D ζ color 1) X.history.original X.test
  let Z := rootWeight (incidentOnlyRow D ζ color 1)
  have hx : x₀ ∈ Icc (0 : ℝ) 1 := (ζ color).property
  have hr : AdmissibleRow R := hrow x₀ hx
  have hZeq : gaussianSelectedSpatialHeat p Z x₀ = rootNormalizer R :=
    rootNormalizer_eq_selected_heat D ζ color hx (fun i => (hr.2.2.2 i).2.1.measurable)
  have hpos : gaussianSelectedSpatialHeat p Z x₀ ≠ 0 :=
    hZeq.symm ▸ (rootNormalizer_pos R (Marked.rootTilt _ R hr)).ne'
  have hM : X.value ζ = gaussianSelectedSpatialHeat p N x₀ / gaussianSelectedSpatialHeat p Z x₀ := by
    have := hfinite x₀ hx
    rw [← rowTestValue_eq_selected_heat D ζ color X.history.original X.test hx hr, row_at_entered_parameter]
    rfl
  have hNum := (eq_div_iff hpos).mp hM
  have hd := incident_tree_heat_of_spatial D ζ color X.history.original X.test hrow hfinite hN
  apply hd.congr_deriv
  let c := incidentVariance D / 2 * sourceEvaluationFor X A
    (sourcePairTest D color (fun _ => sourceRestOverlap D))
    (fun factors => (factors.map (fun Y => Y.value ζ)).prod)
  change (gaussianHeatTrace p N x₀ * gaussianSelectedSpatialHeat p Z x₀ -
    gaussianSelectedSpatialHeat p N x₀ * gaussianHeatTrace p Z x₀) /
      (gaussianSelectedSpatialHeat p Z x₀)^2 = c
  change gaussianHeatTrace p N x₀ =
    c * gaussianSelectedSpatialHeat p Z x₀ + X.value ζ * gaussianHeatTrace p Z x₀ at hmatch
  rw [hmatch, ← hNum]
  apply (div_eq_iff (pow_ne_zero 2 hpos)).mpr
  ring

@[expose] public def WeightedNumeratorControlV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
    GaussianHeatBounds (weightedTreeTest D (incidentOnlyRow D ζ color 1) X.history.original X.test)

@[expose] public def AddressedTraceV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
  ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
    let p := incidentMask D color
    let N := weightedTreeTest D (incidentOnlyRow D ζ color 1) X.history.original X.test
    let Z := rootWeight (incidentOnlyRow D ζ color 1)
    let x₀ : ℝ := ζ color
    gaussianHeatTrace p N x₀ =
      (incidentVariance D / 2 * sourceEvaluationFor X A
        (sourcePairTest D color (fun _ => sourceRestOverlap D))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) *
        gaussianSelectedSpatialHeat p Z x₀ + X.value ζ * gaussianHeatTrace p Z x₀

public theorem incidentTreeHeat_of_spatialTraceV4 (num : WeightedNumeratorControlV4)
    (trace : AddressedTraceV4) : IncidentBondVarianceTreeHeatV3Statement := by
  intro D K tag domain ζ color X hk A hA
  have row (x : ℝ) : AdmissibleRow (incidentOnlyRow D ζ color x) :=
    PartialVarianceDirection.incident.admissible D K tag domain ζ color x
  apply incident_tree_heat_of_trace_match D ζ color X A (fun x _ => row x) _
    (num D K tag domain ζ color X hk) (trace D K tag domain ζ color X hk A hA)
  intro x _
  let G := X.history.original
  let _ : IsProbabilityMeasure (rawLaw (incidentOnlyRow D ζ color x) G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ (row x)).2.2.2.2.2.2.2 _ G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  infer_instance

end SKUpper.Marked.IncidentSpatial
