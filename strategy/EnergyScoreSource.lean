module
public import EnergyDyadicScore

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem measurable_scoreSourceComponent {Ω : Type*} [MeasurableSpace Ω] (β t : ℝ) (l : Fin n)
    {D : Ω → Field n →L[ℝ] Field n} {R S : Ω → Field n}
    (hD : ∀ j l, Measurable (fun z => D z (EuclideanSpace.single j 1) l))
    (hR : Measurable R) (hS : Measurable S) :
    Measurable (fun z => scoreSourceComponent β t l (D z) (R z) (S z)) := by
  have hR' : Measurable (fun z => R z l) := (EuclideanSpace.proj l).continuous.measurable.comp hR
  have hS' (j : Fin n) : Measurable (fun z => S z j) := (EuclideanSpace.proj j).continuous.measurable.comp hS
  have hF : Measurable (fun z => ∑ j : Fin n, (D z (EuclideanSpace.single j 1)) l * S z j) :=
    Finset.measurable_sum _ fun j _ => (hD j l).mul (hS' j)
  have hG : Measurable (fun z => ∑ j : Fin n, ((D z (EuclideanSpace.single j 1)) l)^2) :=
    Finset.measurable_sum _ fun j _ => (hD j l).pow_const 2
  have hE (z : Ω) : (∑ j : Fin n,(D z (EuclideanSpace.single j 1)) l*S z j) = (D z (S z)) l :=
    sum_fieldHessian_components (D z) (S z) l
  simp_rw [hE] at hF
  exact ((((hR'.const_mul 2).mul hF).sub hG).const_mul ((1-t)*β^2))

theorem measurable_uncurry_dyadicScoreSourceComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (j : ℕ) : Measurable (fun z : Paper.Overlap × MarkedSample n =>
      dyadicScoreSourceComponent μ β t ht l z.1 j z.2) := by
  let Ω := Paper.Overlap × MarkedSample n
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let T : Ω → ℝ≥0 × VectorDisorderBrownianSample n := fun z => (vectorDyadicTime z.1 j,z.2.1)
  have hT : Measurable T :=
    ((continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp
      ((Paper.measurable_parisiGridRound _).comp measurable_fst)))).prodMk
        (measurable_fst.comp measurable_snd)
  let X : Ω → Field n := fun z => vectorDyadicState μ β t ht j (vectorDyadicTime z.1 j) z.2.1
  have hX₀ : Measurable ((Function.uncurry (vectorFiniteState s β t ht)) ∘ T) :=
    (measurable_uncurry_vectorFiniteState s β t ht).comp hT
  have hX : Measurable X := by simpa only [Function.comp_def,Function.uncurry,X,T,vectorDyadicState,s] using hX₀
  let Z : Ω → Paper.Overlap × VectorParameter n := fun z => (roundLevel j z.1,(z.2.1.1,X z))
  have hZ : Measurable Z := ((Paper.measurable_parisiGridRound _).comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk hX)
  let D : Ω → Field n →L[ℝ] Field n := fun z => vectorDyadicMovingHessian μ β t ht z.1 j z.2.1
  let R : Ω → Field n := fun z => dyadicRawResidual μ β t ht z.1 j z.2
  let S : Ω → Field n := fun z => dyadicWeightedResidual μ β t ht z.1 j z.2
  have hH (k l : Fin n) : Measurable (fun z => D z (EuclideanSpace.single k 1) l) := by
    let F := fun p : Paper.Overlap × VectorParameter n =>
      vectorFiniteTailHessian s β t p.1 p.2.1 p.2.2 (EuclideanSpace.single k 1) l
    have hF : Measurable F := measurable_vectorFiniteTailHessian_entry s β t k l
    have h₀ : Measurable (F ∘ Z) := hF.comp hZ
    simpa only [Function.comp_def,F,D,Z,X,vectorDyadicMovingHessian,s,roundLevel] using h₀
  have hR : Measurable R := measurable_uncurry_dyadicRawResidual μ β t ht j
  have hS : Measurable S := measurable_uncurry_weightedResidual μ (roundLevel j)
    (Paper.measurable_parisiGridRound _) (fun q => dyadicRawResidual μ β t ht q j) hR
  exact measurable_scoreSourceComponent β t l hH hR hS

theorem measurable_uncurry_measureScoreSourceComponent (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) : Measurable (Function.uncurry (measureScoreSourceComponent μ β t ht l)) := by
  apply measurable_of_tendsto_metrizable (measurable_uncurry_dyadicScoreSourceComponent μ β t ht l)
  exact tendsto_pi_nhds.mpr fun z => tendsto_dyadicScoreSourceComponent μ β t ht l z.1 z.2

def scoreSourceComponentBound (n : ℕ) (β t : ℝ) : ℝ :=
  ‖(1-t)*β^2‖*(2*(2*Real.sqrt n)*(n*(2*(2*Real.sqrt n)))+(n:ℝ)*(n:ℝ)^2)

theorem scoreSourceComponent_bound (β t : ℝ) (l : Fin n) (D : Field n →L[ℝ] Field n) (R S : Field n)
    (hD : ‖D‖ ≤ (n:ℝ)) (hR : ‖R‖ ≤ 2*Real.sqrt n) (hS : ‖S‖ ≤ 2*(2*Real.sqrt n)) :
    ‖scoreSourceComponent β t l D R S‖ ≤ scoreSourceComponentBound n β t := by
  have hDS := (PiLp.norm_apply_le (D S) l).trans
    ((D.le_opNorm S).trans (mul_le_mul hD hS (norm_nonneg _) (Nat.cast_nonneg _)))
  have hRS : ‖2*R l*(D S) l‖ ≤ 2*(2*Real.sqrt n)*(n*(2*(2*Real.sqrt n))) := by
    simp only [norm_mul,Real.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le R l).trans hR) (by norm_num))
      hDS (norm_nonneg _) (by positivity)
  have hT : ‖∑ j : Fin n, (D (EuclideanSpace.single j 1) l)^2‖ ≤ (n:ℝ)*(n:ℝ)^2 := by
    calc
      _ ≤ ∑ j : Fin n, ‖(D (EuclideanSpace.single j 1) l)^2‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (n:ℝ)^2 := Finset.sum_le_sum fun j _ => by
        have hb := (PiLp.norm_apply_le (D (EuclideanSpace.single j 1)) l).trans (D.le_opNorm _)
        rw [PiLp.norm_single,norm_one,mul_one] at hb
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb.trans hD) 2
      _ = _ := by simp
  rw [scoreSourceComponent,scoreSourceComponentBound,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hRS hT)) (norm_nonneg _)

theorem dyadicScoreSourceComponent_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) :
    ‖dyadicScoreSourceComponent μ β t ht l q j z‖ ≤ scoreSourceComponentBound n β t :=
  scoreSourceComponent_bound β t l _ _ _ (norm_vectorFiniteTailHessian_le _ β t _ z.1.1 _)
    (dyadicRawResidual_bound μ β t ht q j z) (weightedResidual_bound μ (roundLevel j)
      (fun q => dyadicRawResidual μ β t ht q j) _ (by positivity)
      (fun q => dyadicRawResidual_bound μ β t ht q j) q z)

theorem measureScoreSourceComponent_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (l : Fin n) (q : Paper.Overlap) (z : MarkedSample n) :
    ‖measureScoreSourceComponent μ β t ht l q z‖ ≤ scoreSourceComponentBound n β t :=
  le_of_tendsto (tendsto_dyadicScoreSourceComponent μ β t ht l q z).norm
    (.of_forall fun j => dyadicScoreSourceComponent_bound μ β t ht l q j z)

end
end SKSharp.Energy
