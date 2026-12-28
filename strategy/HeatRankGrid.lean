module
public import HeatRankFinite
public import HeatThermalExpansion
public import HeatPositiveChoice
public import SpineLabels

@[expose] public section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type}

abbrev chargedLevel (T : CompactTree (Name O)) (i : ℕ) : ClockLevel :=
  T.sharedLevel (mark i false) (mark i true)

def rankObservable (c : ClockLevel → ℝ) (H : (O → Configuration n) → ℝ) (A : Labels)
    (e : ℕ → ℕ → ℕ) : EndpointObservable (n+1) (Name O) :=
  fun t q σ => ∑ i ∈ A,c (chargedLevel (realize t q) i) * powerObservable Q.alpha Q.center H A (e i) t q σ

def rankedMoment (μ : Paper.ParisiMeasure) (c : ClockLevel → ℝ) (H : (O → Configuration n) → ℝ)
    (A : Labels) (e : ℕ → ℕ → ℕ) :=
  endpointValue Q.physicalModel μ Q.floor id (Q.rankObservable c H A e)

abbrev rankedVariation (μ : Paper.ParisiMeasure) (v : CompactWeights) (H : (O → Configuration n) → ℝ)
    (A : Labels) (e : ℕ → ℕ → ℕ) (c : ClockLevel → ℝ) (T : CompactTree (Name O)) :=
  T.variation v (tags marks A) (Q.rankedMoment μ c H A e)

theorem rankedMoment_sum (μ : Paper.ParisiMeasure) (c : ClockLevel → ℝ) (H : (O → Configuration n) → ℝ)
    (A : Labels) (e : ℕ → ℕ → ℕ) (T : CompactTree (Name O)) :
    Q.rankedMoment μ c H A e T=∑ i ∈ A,c (chargedLevel T i)*Q.powerMoment μ H A (e i) T := by
  unfold rankedMoment endpointValue rankObservable
  dsimp only
  rw [realize_shapeOf]
  let _ := outcomeSingleton (S := Configuration (n+1)) (shapeOf T).1
  let _ := spinLaw_probability Q.physicalModel μ Q.floor (shapeOf T).1
    (mapClocks id (shapeOf T).1 (CompactShape.clip 0 (shapeOf T).1 (shapeOf T).2))
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [integral_const_mul,endpointValue]

theorem powerMoment_one (μ : Paper.ParisiMeasure) (A : Labels) (T : CompactTree (Name O)) :
    Q.powerMoment μ (fun _ => 1) A (fun _ => 0) T=1 := by
  unfold powerMoment endpointValue powerObservable
  dsimp only
  simp only [pow_zero,Finset.prod_const_one,mul_one]
  let _ := spinLaw_probability Q.physicalModel μ Q.floor (shapeOf T).1
    (mapClocks id (shapeOf T).1 (CompactShape.clip 0 (shapeOf T).1 (shapeOf T).2))
  rw [integral_const,probReal_univ,one_smul]

theorem rankedMoment_nonneg (μ : Paper.ParisiMeasure) (c : ClockLevel → ℝ) (hc : ∀ q,0≤c q)
    (H : (O → Configuration n) → ℝ) (hH : ∀ w,0≤H w) (A : Labels) (e : ℕ → ℕ → ℕ) (T : CompactTree (Name O)) :
    0≤Q.rankedMoment μ c H A e T := by
  rw [rankedMoment_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (Q.powerMoment_nonneg μ H hH A (e i) T)

theorem continuous_rankObservable {c : ClockLevel → ℝ} (hc : Continuous c)
    (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ → ℕ)
    (t : CompactShape (Name O)) (σ : Outcome (Configuration (n+1)) t) :
    Continuous (fun q => Q.rankObservable c H A e t q σ) :=
  continuous_finsetSum A (fun i _ => (hc.comp (continuous_sharedLevel _ _ t)).mul
    (continuous_powerObservable Q.alpha Q.center_continuous H A (e i) t σ))

theorem rankObs_bound (c : ClockLevel → ℝ) {K : ℝ} (hc : ∀ q, ‖c q‖≤K)
    (H : (O → Configuration n) → ℝ) {C : ℝ} (hH : ∀ z, |H z|≤C)
    (A : Labels) (e : ℕ → ℕ → ℕ) (t : CompactShape (Name O)) (q : clocks t)
    (σ : Outcome (Configuration (n+1)) t) :
    ‖Q.rankObservable c H A e t q σ‖≤∑ i ∈ A,K*(C*∏ j ∈ A,Q.scalarRate^(e i j)) := by
  unfold rankObservable
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc _) (Q.powerObs_bound H hH A (e i) t q σ) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))

variable {Y : Type*} {l : Filter Y} [l.IsCountablyGenerated] {μ : Y → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}

def rankTests (hμ : Tendsto μ l (𝓝 ν))
    {c : ClockLevel → ℝ} (hc : Continuous c) {K : ℝ} (hK : 0≤K) (hCdf : ∀ q, ‖c q‖≤K)
    (H : (O → Configuration n) → ℝ) {C : ℝ} (hC : 0≤C) (hH : ∀ w, |H w|≤C)
    (A : Labels) (e : ℕ → ℕ → ℕ) : TreeTests l (Name O) :=
  endpointTests Q.physicalModel Q.floor hμ monotone_id rfl continuous_id
    (fun _ => Q.rankObservable c H A e) (Q.rankObservable c H A e)
    (fun _ t σ => Q.continuous_rankObservable hc H A e t σ)
    (fun _ => ⟨∑ i ∈ A,K*(C*∏ j ∈ A,Q.scalarRate^(e i j)),by positivity [Q.scalarRate_pos],
      fun _ t _ q σ => Q.rankObs_bound c hCdf H hH A e t q σ⟩)
    (fun t _ _ hq σ => (Q.continuous_rankObservable hc H A e t σ).continuousAt.tendsto.comp
      ((clockTendsto_iff t _ _).mp hq))

theorem rankedVariation_tendsto (hμ : Tendsto μ l (𝓝 ν))
    {v : Measure ClockLevel} [IsFiniteMeasure v] (hv : ∀ q, v {q}=0)
    (round : Y → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
    (hr' : ∀ q, Tendsto (fun k => round k q) l (𝓝 q))
    {c : ClockLevel → ℝ} (hc : Continuous c) {K : ℝ} (hK : 0≤K) (hCdf : ∀ q, ‖c q‖≤K)
    (H : (O → Configuration n) → ℝ) {C : ℝ} (hC : 0≤C) (hH : ∀ w, |H w|≤C)
    (A : Labels) (e : ℕ → ℕ → ℕ) (T : CompactTree (Name O)) :
    Tendsto (fun k => Q.rankedVariation (μ k) (.ofFree Q.floor (v.map (round k))) H A e c T) l
      (𝓝 (Q.rankedVariation ν (.ofFree Q.floor v) H A e c T)) :=
  (Q.rankTests hμ hc hK hCdf H hC hH A e).variation_converge hv round hr hr' Q.floor (tags marks A) T

variable [Fintype O]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem grid_rankedVariation (G : GridLaw) (hFloor : G.floor=Q.floor)
    (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ → ℕ) (c : ClockLevel → ℝ)
    (T : GridTree (Name O) (G.steps+2)) (hT : valid (G.steps+2) ∅ T.expand) :
    let P := Q.schedule G
    P.rankVariation A T.expand (fun U =>
      ∑ i ∈ A,c (G.clock (P.markHeight U i))*P.normalizedPower H A (e i) U) =
      Q.rankedVariation G.profile G.weight H A e c (T.compact G.clock) := by
  let P := Q.schedule G
  have hMass : P.mass = G.mass := funext (G.rowSchedule_mass _ _ _ _ _ _ _ _ _)
  change variationSum P.mass (G.steps+2) (P.mass (G.steps+2)) (tags marks A) T.expand _ = _
  rw [hMass]
  apply GridTree.variation_compact
  intro U hU
  have hU' : valid (G.steps+2) A U.expand := by
    change GridTree.expLabels U = (active A).val
    change GridTree.expLabels T = (active (O := O) ∅).val at hT
    rw [hU,hT,tags_labels]
  rw [Q.rankedMoment_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hq : G.clock 0=1 := by rw [← G.schemeClock_eq]; rfl
  have hX := count_valid hU' ((active_mark A i false).mpr hi)
  have hY := count_valid hU' ((active_mark A i true).mpr hi)
  have hHeight := (GridTree.compact_pairHeight G.clock hq _ _ U hX hY).2
  change c (G.clock (P.markHeight U.expand i))*P.normalizedPower H A (e i) U.expand =
    c (chargedLevel (U.compact G.clock) i)*Q.powerMoment G.profile H A (e i) (U.compact G.clock)
  rw [show chargedLevel (U.compact G.clock) i=G.clock (P.markHeight U.expand i) from hHeight]
  exact congrArg (c (G.clock (P.markHeight U.expand i))*·) (Q.grid_powerMoment G hFloor H A (e i) U hU')

theorem grid_rankedMass (G : GridLaw) (_hFloor : G.floor=Q.floor) (A : Labels) (c : ClockLevel → ℝ)
    (T : GridTree (Name O) (G.steps+2)) (hT : valid (G.steps+2) ∅ T.expand) :
    let P := Q.schedule G
    P.rankVariation A T.expand (P.rankMassTest (fun i U => c (G.clock (P.markHeight U i))) A) =
      Q.rankedVariation G.profile G.weight (fun _ => 1) A (fun _ _ => 0) c (T.compact G.clock) := by
  let P := Q.schedule G
  have hMass : P.mass = G.mass := funext (G.rowSchedule_mass _ _ _ _ _ _ _ _ _)
  change variationSum P.mass (G.steps+2) (P.mass (G.steps+2)) (tags marks A) T.expand _ = _
  rw [hMass]
  apply GridTree.variation_compact
  intro U hU
  have hU' : valid (G.steps+2) A U.expand := by
    change GridTree.expLabels U = (active A).val
    change GridTree.expLabels T = (active (O := O) ∅).val at hT
    rw [hU,hT,tags_labels]
  rw [Q.rankedMoment_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hq : G.clock 0=1 := by rw [← G.schemeClock_eq]; rfl
  have hX := count_valid hU' ((active_mark A i false).mpr hi)
  have hY := count_valid hU' ((active_mark A i true).mpr hi)
  have hHeight := (GridTree.compact_pairHeight G.clock hq _ _ U hX hY).2
  change c (G.clock (P.markHeight U.expand i)) =
    c (chargedLevel (U.compact G.clock) i)*Q.powerMoment G.profile (fun _ => 1) A (fun _ => 0) (U.compact G.clock)
  rw [show chargedLevel (U.compact G.clock) i=G.clock (P.markHeight U.expand i) from hHeight,
    Q.powerMoment_one,mul_one]

end
end SKSharp.Heat.CompactRow
