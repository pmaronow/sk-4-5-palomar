module
public import EnergyStieltjesGrid
public import EnergyMarkedNode

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def finiteResidualAt (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : VectorDisorderBrownianSample n × Configuration n) : Field n :=
  spinVector z.2 - vectorFiniteTailGradient s β t q z.1.1
    (vectorFiniteState s β t ht (q:ℝ).toNNReal z.1)

theorem measurable_uncurry_finiteResidualAt (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun p : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      finiteResidualAt s β t ht p.1 p.2) := by
  let Ω := Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n)
  let q := fun p : Ω => p.1
  let Y : Ω → ℝ≥0 × VectorDisorderBrownianSample n := fun p => ((p.1:ℝ).toNNReal,p.2.1)
  let X := fun p : Ω => vectorFiniteState s β t ht (p.1:ℝ).toNNReal p.2.1
  have hq : Measurable q := measurable_fst
  have hY₁ : Measurable (fun p : Ω => (p.1:ℝ).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp hq)
  have hp : Measurable (fun p : Ω => p.2.1) := measurable_fst.comp measurable_snd
  have hY : Measurable Y := hY₁.prodMk hp
  have hX₀ : Measurable (Function.uncurry (vectorFiniteState (n:=n) s β t ht) ∘ Y) :=
    (measurable_uncurry_vectorFiniteState s β t ht).comp hY
  have hX : Measurable X := by simp only [X,Function.comp_def,Function.uncurry,Y] at hX₀ ⊢; exact hX₀
  let Z : Ω → Paper.Overlap × VectorParameter n := fun p => (p.1,(p.2.1.1,X p))
  have hZ : Measurable Z := hq.prodMk ((measurable_fst.comp hp).prodMk hX)
  let F := fun p : Paper.Overlap × VectorParameter n =>
    vectorFiniteTailGradient s β t p.1 p.2.1 p.2.2
  have hF : Measurable F := measurable_vectorFiniteTailGradient s β t
  have hFZ : Measurable (F ∘ Z) := hF.comp hZ
  have hSpin : Measurable (fun p : Ω => spinVector p.2.2) :=
    (measurable_of_finite spinVector).comp (measurable_snd.comp measurable_snd)
  exact hSpin.sub hFZ

theorem finiteResidualAt_node (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (i : ℕ) (hi : i ≤ k+2) (z : VectorDisorderBrownianSample n × Configuration n) :
    finiteResidualAt s β t ht ⟨s.q i,s.q_nonneg hi,s.q_le_one hi⟩ z = nodeRawResidual s β t ht i z := by
  unfold finiteResidualAt nodeRawResidual nodeRawMean vectorFiniteJointState
  rw [vectorFiniteTailGradient_at_node s β t i hi]

def dyadicRawResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : VectorDisorderBrownianSample n × Configuration n) : Field n :=
  spinVector z.2-vectorDyadicSpinMean μ β t ht q j z.1

def measureRawResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : VectorDisorderBrownianSample n × Configuration n) : Field n :=
  spinVector z.2-vectorMeasureSpinMean μ β t ht q z.1

theorem dyadicRawResidual_eq_rounding (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : VectorDisorderBrownianSample n × Configuration n) :
    dyadicRawResidual μ β t ht q j z =
      finiteResidualAt (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
        (Paper.parisiGridRound (vectorDyadicIndex j) q) z := rfl

theorem dyadicRawResidual_eq_node (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : VectorDisorderBrownianSample n × Configuration n) :
    dyadicRawResidual μ β t ht q j z =
      nodeRawResidual (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
        (vectorDyadicTimeIndex q j) z := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let i := vectorDyadicTimeIndex q j
  have hi : i ≤ (vectorDyadicIndex j+1)+2 := (vectorDyadicTimeIndex_le q j).trans (by omega)
  have he : Paper.parisiGridRound (vectorDyadicIndex j) q = ⟨s.q i,s.q_nonneg hi,s.q_le_one hi⟩ :=
    Subtype.ext (vectorDyadicTimeIndex_node μ q j).symm
  rw [dyadicRawResidual_eq_rounding,he,finiteResidualAt_node s β t ht i hi]

theorem tendsto_dyadicRawResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : VectorDisorderBrownianSample n × Configuration n) :
    Tendsto (fun j => dyadicRawResidual μ β t ht q j z) atTop (𝓝 (measureRawResidual μ β t ht q z)) :=
  tendsto_const_nhds.sub (tendsto_vectorDyadicSpinMean μ β t ht q z.1)

theorem dyadicRawResidual_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : VectorDisorderBrownianSample n × Configuration n) :
    ‖dyadicRawResidual μ β t ht q j z‖ ≤ 2*Real.sqrt (n:ℝ) := by
  rw [dyadicRawResidual_eq_rounding]
  unfold finiteResidualAt
  refine (norm_sub_le _ _).trans (add_le_add (norm_spinVector z.2).le
    (norm_vectorFiniteTailGradient_le _ β t _ z.1.1 _) |>.trans_eq ?_)
  ring

theorem measureRawResidual_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : VectorDisorderBrownianSample n × Configuration n) :
    ‖measureRawResidual μ β t ht q z‖ ≤ 2*Real.sqrt (n:ℝ) :=
  le_of_tendsto (tendsto_dyadicRawResidual μ β t ht q z).norm
    (.of_forall fun j => dyadicRawResidual_bound μ β t ht q j z)

end
end SKSharp.Energy
