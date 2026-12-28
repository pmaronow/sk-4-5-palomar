module
public import EnergyFiniteScore
public import EnergyWeightedNode
public import QuantitativePaper.VectorDyadicMovingHessianEnergy

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def scoreSourceComponent (β t : ℝ) (l : Fin n) (D : Field n →L[ℝ] Field n) (R S : Field n) : ℝ :=
  ((1-t)*β^2)*(2*R l*(D S) l - ∑ j : Fin n,(D (EuclideanSpace.single j 1) l)^2)

def dyadicScoreSourceComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) : ℝ :=
  scoreSourceComponent β t l (vectorDyadicMovingHessian μ β t ht q j z.1)
    (dyadicRawResidual μ β t ht q j z) (dyadicWeightedResidual μ β t ht q j z)

def measureScoreSourceComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) : ℝ :=
  scoreSourceComponent β t l (vectorMeasureHessian μ β t q z.1.1
    (vectorMeasureState μ β t ht (q:ℝ).toNNReal z.1))
    (measureRawResidual μ β t ht q z) (measureWeightedResidual μ β t ht q z)

def spinScoreComponent (m : Field n) (σ : Configuration n) (l : Fin n) : ℝ :=
  2*m l*spinVector σ l-(m l)^2

def dyadicScoreComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) : ℝ :=
  spinScoreComponent (vectorDyadicSpinMean μ β t ht q j z.1) z.2 l

def measureScoreComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) : ℝ :=
  spinScoreComponent (vectorMeasureSpinMean μ β t ht q z.1) z.2 l

theorem dyadicScoreComponent_eq_node (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) :
    dyadicScoreComponent μ β t ht l q j z =
      finiteMarkedScoreComponent (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
        (vectorDyadicTimeIndex q j) l z := by
  have h := dyadicRawResidual_eq_node μ β t ht q j z
  change spinVector z.2-vectorDyadicSpinMean μ β t ht q j z.1 =
    spinVector z.2-finiteNodeMean (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
      (vectorDyadicTimeIndex q j) z.1 at h
  unfold dyadicScoreComponent spinScoreComponent finiteMarkedScoreComponent
  rw [sub_right_inj.mp h]

theorem dyadicScoreSourceComponent_eq_node (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) :
    dyadicScoreSourceComponent μ β t ht l q j z =
      finiteMarkedScoreSourceComponent (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
        (vectorDyadicTimeIndex q j) l z := by
  have hQ := vectorDyadicTimeIndex_node μ q j
  unfold dyadicScoreSourceComponent finiteMarkedScoreSourceComponent scoreSourceComponent finiteNodeHessian
  rw [dyadicRawResidual_eq_node,dyadicWeightedResidual_eq_node,vectorDyadicMovingHessian_eq_node,hQ]
  rfl

theorem continuous_spinScoreComponent (σ : Configuration n) (l : Fin n) :
    Continuous (fun m : Field n => spinScoreComponent m σ l) := by
  unfold spinScoreComponent
  have he := (EuclideanSpace.proj l (𝕜 := ℝ)).continuous
  exact ((continuous_const.mul he).mul continuous_const).sub (he.pow 2)

theorem measurable_measureScoreComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) : Measurable (measureScoreComponent μ β t ht l q) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (continuous_spinScoreComponent σ l).measurable.comp
    ((adapted_vectorMeasureSpinMean μ β t ht q).mono ((vectorBrownianFiltration n).le _) le_rfl)

theorem measurable_dyadicScoreComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) : Measurable (dyadicScoreComponent μ β t ht l q j) := by
  apply measurable_from_prod_countable_left
  intro σ
  simp_rw [dyadicScoreComponent_eq_node]
  exact (finiteMarkedScoreComponent_meas_at _ β t ht _ l σ).mono ((vectorBrownianFiltration n).le _) le_rfl

theorem dyadicScoreComponent_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) : ‖dyadicScoreComponent μ β t ht l q j z‖ ≤ 3 := by
  rw [dyadicScoreComponent_eq_node]
  exact finiteMarkedScoreComponent_bound _ β t ht _ l z

theorem tendsto_dyadicScoreComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) :
    Tendsto (fun j => dyadicScoreComponent μ β t ht l q j z) atTop
      (𝓝 (measureScoreComponent μ β t ht l q z)) :=
  ((continuous_spinScoreComponent z.2 l).tendsto _).comp (tendsto_vectorDyadicSpinMean μ β t ht q z.1)

theorem measureScoreComponent_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) : ‖measureScoreComponent μ β t ht l q z‖ ≤ 3 :=
  le_of_tendsto (tendsto_dyadicScoreComponent μ β t ht l q z).norm
    (.of_forall fun j => dyadicScoreComponent_bound μ β t ht l q j z)

theorem continuous_scoreSourceComponent (β t : ℝ) (l : Fin n) :
    Continuous (fun p : (Field n →L[ℝ] Field n) × Field n × Field n =>
      scoreSourceComponent β t l p.1 p.2.1 p.2.2) := by
  unfold scoreSourceComponent
  let Ω := (Field n →L[ℝ] Field n) × Field n × Field n
  have he := (EuclideanSpace.proj l (𝕜 := ℝ)).continuous
  have hR : Continuous (fun p : Ω => p.2.1 l) := he.comp (continuous_fst.comp continuous_snd)
  have hD : Continuous (fun p : Ω => p.1 p.2.2 l) :=
    he.comp (continuous_fst.clm_apply (continuous_snd.comp continuous_snd))
  have hT (j : Fin n) : Continuous (fun p : (Field n →L[ℝ] Field n) × Field n × Field n =>
      ((p.1 (EuclideanSpace.single j 1)) l)^2) :=
    (he.comp (continuous_fst.clm_apply continuous_const)).pow 2
  have hU := continuous_finsetSum Finset.univ (fun j _ => hT j)
  exact continuous_const.mul (((continuous_const.mul hR).mul hD).sub hU)

theorem tendsto_dyadicScoreSourceComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) :
    Tendsto (fun j => dyadicScoreSourceComponent μ β t ht l q j z) atTop
      (𝓝 (measureScoreSourceComponent μ β t ht l q z)) :=
  ((continuous_scoreSourceComponent β t l).tendsto _).comp
    ((tendsto_vectorDyadicMovingHessian μ β t ht q z.1).prodMk_nhds
      ((tendsto_dyadicRawResidual μ β t ht q z).prodMk_nhds (tendsto_dyadicWeightedResidual μ β t ht q z)))

end
end SKSharp.Energy
