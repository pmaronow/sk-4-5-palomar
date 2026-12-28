module
public import SKUpper.MarkedAdapters.NormalizedDensityLimit
public import SKUpper.MarkedAdapters.NativeEdgeTower
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper
open scoped Topology

namespace SKUpper.Marked

open private edgeLogWeight integrable_freshEdge_density integral_freshEdge_density from
  SKUpper.MarkedAdapters.IncidentShiftAnalysis

attribute [local irreducible] rowPotential gridPotential

theorem continuous_moving_edgeField {m : ℕ} (R : Level → CascadeRow m)
    (hc : ∀ i, Continuous (fun p : Level × Level => (R p.1).clock i p.2))
    (a : Level) (w : VectorBrownianSample m) :
    Continuous (fun p : (Level × (Fin m → ℝ)) × Level => edgeField (R p.1.1) a p.1.2 w p.2) := by
  apply continuous_pi
  intro i
  have hb := (hc i).comp (continuous_fst.fst.prodMk continuous_snd :
    Continuous (fun p : (Level × (Fin m → ℝ)) × Level => (p.1.1,p.2)))
  have ha := (hc i).comp (continuous_fst.fst.prodMk continuous_const :
    Continuous (fun p : (Level × (Fin m → ℝ)) × Level => (p.1.1,a)))
  change Continuous (fun p : (Level × (Fin m → ℝ)) × Level => p.1.2 i +
    Paper.canonicalBrownian (((R p.1.1).clock i p.2 - (R p.1.1).clock i a).toNNReal) (w i))
  exact ((continuous_apply i).comp continuous_fst.snd).add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp (hb.sub ha)))

private theorem tendsto_moving_edgeLogWeight {m : ℕ} (R : Level → CascadeRow m)
    (hc : ∀ i, Continuous (fun p : Level × Level => (R p.1).clock i p.2))
    (g : Couplings m) (hU : Continuous (fun p : Level × Level × (Fin m → ℝ) => rowPotential (R p.1) g p.2.1 p.2.2))
    {t : Level} {ts : ℕ → Level} (ht : Tendsto ts atTop (𝓝 t))
    (hμ : ∀ u, (R u).μ = (R t).μ) (hs : ∀ u, (R u).s = (R t).s)
    (a b : Level) {x : Fin m → ℝ} {xs : ℕ → Fin m → ℝ} (hx : Tendsto xs atTop (𝓝 x))
    (w : VectorBrownianSample m) :
    Tendsto (fun j => edgeLogWeight (R (ts j)) g a b (xs j) w) atTop (𝓝 (edgeLogWeight (R t) g a b x w)) := by
  by_cases hab : a = b
  · simp only [edgeLogWeight, ite_eq_left hab]
    exact tendsto_const_nhds
  let X := (Level × (Fin m → ℝ)) × Level
  let U : X → ℝ := fun p => rowPotential (R p.1.1) g p.2 (edgeField (R p.1.1) a p.1.2 w p.2)
  have hU' : Continuous U := hU.comp (f := fun p : X => (p.1.1,p.2,edgeField (R p.1.1) a p.1.2 w p.2))
    (continuous_fst.fst.prodMk (continuous_snd.prodMk (continuous_moving_edgeField R hc a w)))
  let ν := (QuantitativeFollowup.parisiFreeMeasure (R t).μ (R t).s).restrict (Ioo a b)
  have hP (r : Level) : Tendsto (fun j => U ((ts j,xs j),r)) atTop (𝓝 (U ((t,x),r))) :=
    (hU'.tendsto _).comp ((ht.prodMk_nhds hx).prodMk_nhds tendsto_const_nhds)
  have hI : Tendsto (fun j => ∫ r, U ((ts j,xs j),r) ∂ν) atTop (𝓝 (∫ r, U ((t,x),r) ∂ν)) := by
    let S : Set X := ((univ : Set Level).prod (Metric.closedBall x 1)).prod (univ : Set Level)
    have hS : IsCompact S := (isCompact_univ.prod (isCompact_closedBall x 1)).prod isCompact_univ
    obtain ⟨C,hC⟩ := (hS.image hU'.abs).bddAbove
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact .of_forall fun j => (hU'.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · filter_upwards [hx.eventually (Metric.closedBall_mem_nhds x zero_lt_one)] with j hj
      exact .of_forall fun r => by
        rw [Real.norm_eq_abs]
        exact hC (mem_image_of_mem _ (show ((ts j,xs j),r) ∈ S from ⟨⟨mem_univ _,hj⟩,mem_univ _⟩))
    · exact integrable_const _
    · exact .of_forall hP
  have h := (((hP b).const_mul (((R t).μ : Measure Level).real (Iio b))).sub
    ((hP a).const_mul (Paper.parisiCDF (R t).μ a))).sub hI
  simpa only [edgeLogWeight, ite_eq_right hab, hμ, hs, U, ν, edgeField_self] using h

theorem tendsto_moving_edgeIntegral {m : ℕ} (R : Level → CascadeRow m) (hr : ∀ u, AdmissibleRow (R u))
    (hc : ∀ i, Continuous (fun p : Level × Level => (R p.1).clock i p.2))
    (g : Couplings m) (hU : Continuous (fun p : Level × Level × (Fin m → ℝ) => rowPotential (R p.1) g p.2.1 p.2.2))
    {t : Level} {ts : ℕ → Level} (ht : Tendsto ts atTop (𝓝 t))
    (hμ : ∀ u, (R u).μ = (R t).μ) (hs : ∀ u, (R u).s = (R t).s)
    {a b : Level} (hab : a ≤ b) {x : Fin m → ℝ} {xs : ℕ → Fin m → ℝ} (hx : Tendsto xs atTop (𝓝 x))
    (F : ℕ → VectorBrownianSample m → ℝ) (G : VectorBrownianSample m → ℝ)
    (hF : ∀ j, Measurable (F j)) (hB : ∀ j w, |F j w| ≤ 1)
    (hlim : ∀ w, Tendsto (fun j => F j w) atTop (𝓝 (G w))) :
    Tendsto (fun j => ∫ w, F j w ∂freshEdge (R (ts j)) g a b (xs j)) atTop (𝓝 (∫ w, G w ∂freshEdge (R t) g a b x)) := by
  let W (u : Level) (y : Fin m → ℝ) (w : VectorBrownianSample m) := Real.exp (edgeLogWeight (R u) g a b y w)
  have mono u k := ((hr u).2.2.2 k).2.1
  have hW u y : Integrable (W u y) (vectorBrownianMeasure m) := integrable_freshEdge_density (R u) (mono u) g a b y
  have weight u y (J : VectorBrownianSample m → ℝ) :
      (∫ w, J w ∂freshEdge (R u) g a b y) = ∫ w, W u y w * J w ∂vectorBrownianMeasure m :=
    integral_freshEdge_density (R u) (mono u) g a b y J
  have hmass (u) (y) : (∫ w, W u y w ∂vectorBrownianMeasure m) = 1 := by
    have := edgeProb (R u) (hr u) g a b y hab
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using (weight u y (fun _ => 1)).symm
  have hD w : Tendsto (fun j => W (ts j) (xs j) w) atTop (𝓝 (W t x w)) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_moving_edgeLogWeight R hc g hU ht hμ hs a b hx w)
  simp_rw [weight]
  exact integrals_of_moving_probability_densities (fun j => W (ts j) (xs j)) (W t x)
    (fun j => hW _ _) (hW _ _) (fun _ _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    (fun j => hmass _ _) (hmass _ _) (.of_forall hD) F G hF 1 hB (.of_forall hlim)

end SKUpper.Marked
