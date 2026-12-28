module
public import EnergyScoreSource
public import EnergyMarks
public import EnergyTimeGrid

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

abbrev gridMarkedLaw (n : ℕ) (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (j : ℕ) :
    Measure (MarkedSample n) := vectorFiniteSpinPathLaw (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t a ht

def gridTestedScore (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (H : MarkedSample n → ℝ)
    (l : Fin n) (j : ℕ) (q : Paper.Overlap) : ℝ :=
  ∫ z, H z*dyadicScoreComponent μ β t ht l q j z ∂gridMarkedLaw n μ β t a ht j

def gridTestedSource (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (H : MarkedSample n → ℝ)
    (l : Fin n) (j : ℕ) (q : Paper.Overlap) : ℝ :=
  ∫ z, H z*dyadicScoreSourceComponent μ β t ht l q j z ∂gridMarkedLaw n μ β t a ht j

def measureTestedSource (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (H : MarkedSample n → ℝ)
    (l : Fin n) (q : Paper.Overlap) : ℝ :=
  ∫ z, H z*measureScoreSourceComponent μ β t ht l q z ∂vectorMeasureSpinPathLaw μ β t a ht

theorem measurable_gridTestedSource (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (hH : Measurable H) (l : Fin n) (j : ℕ) :
    Measurable (gridTestedSource μ β t a ht H l j) := by
  let : IsProbabilityMeasure (gridMarkedLaw n μ β t a ht j) := vectorFiniteSpinPathLaw_probability _ β t a ht
  exact ((hH.comp measurable_snd).mul (measurable_uncurry_dyadicScoreSourceComponent μ β t ht l j)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

theorem measurable_measureTestedSource (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (hH : Measurable H) (l : Fin n) :
    Measurable (measureTestedSource μ β t a ht H l) := by
  let : IsProbabilityMeasure (vectorMeasureSpinPathLaw (n:=n) μ β t a ht) :=
    vectorMeasureSpinPathLaw_probability μ β t a ht
  exact ((hH.comp measurable_snd).mul (measurable_uncurry_measureScoreSourceComponent μ β t ht l)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

theorem gridTestedSource_bound (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (hH : ∀ z, ‖H z‖ ≤ 1) (l : Fin n) (j : ℕ) (q : Paper.Overlap) :
    ‖gridTestedSource μ β t a ht H l j q‖ ≤ scoreSourceComponentBound n β t := by
  let Q := gridMarkedLaw n μ β t a ht j
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability _ β t a ht
  have he : ∀ᵐ z ∂Q, ‖H z*dyadicScoreSourceComponent μ β t ht l q j z‖ ≤ scoreSourceComponentBound n β t :=
    .of_forall fun z => by
      rw [norm_mul]
      exact (mul_le_mul (hH z) (dyadicScoreSourceComponent_bound μ β t ht l q j z)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change ‖∫ z, H z*dyadicScoreSourceComponent μ β t ht l q j z ∂Q‖ ≤ _
  simpa using norm_integral_le_of_norm_le (integrable_const _) he

theorem gridTestedSource_round (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (l : Fin n) (j : ℕ) (q : Paper.Overlap) :
    gridTestedSource μ β t a ht H l j (roundLevel j q) = gridTestedSource μ β t a ht H l j q := by
  have hi : vectorDyadicTimeIndex (roundLevel j q) j = vectorDyadicTimeIndex q j := by
    change gridIndex j (roundLevel j q)+1 = gridIndex j q+1
    rw [← gridLevel_gridIndex,gridIndex_gridLevel j _ (gridIndex_le j q)]
  simp only [gridTestedSource,dyadicScoreSourceComponent_eq_node,hi]

def gridScoreError (n : ℕ) (β t : ℝ) : ℝ :=
  (Fintype.card (Configuration n):ℝ)*(nodeSquareStepError n β t+nodeSourceMotionBound n β t)

set_option maxHeartbeats 850000 in
theorem gridTestedScore_step (μ : Paper.ParisiMeasure) (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (H : MarkedSample n → ℝ) (hHb : ∀ z, ‖H z‖ ≤ 1) (l : Fin n) (j i : ℕ)
    (hi : i < vectorDyadicIndex j+1)
    (hH : ∀ σ : Configuration n, Measurable[vectorBrownianFiltration n (gridReal j i).toNNReal]
      (fun ω => H (ω,σ))) :
    |(gridTestedScore μ β t a ht.le H l j (gridLevel j (i+1))-
      gridTestedScore μ β t a ht.le H l j (gridLevel j i))-
      gridWidth j*gridTestedSource μ β t a ht.le H l j (gridLevel j (i+1))| ≤
      gridScoreError n β t*gridWidth j*Real.sqrt (gridWidth j) := by
  let T := gridLevel j i
  let U := gridLevel j (i+1)
  let Q := gridMarkedLaw n μ β t a ht.le j
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability _ β t a ht.le
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let X := fun z : MarkedSample n =>
    dyadicScoreComponent μ β t ht.le l U j z-dyadicScoreComponent μ β t ht.le l T j z
  let Y := dyadicScoreSourceComponent μ β t ht.le l U j
  let S := gridWidth j
  let E := (nodeSquareStepError n β t+nodeSourceMotionBound n β t)*S*Real.sqrt S
  have hT : vectorDyadicTimeIndex T j = i+1 := by
    change gridIndex j (gridLevel j i)+1 = i+1
    rw [gridIndex_gridLevel j i hi.le]
  have hU : vectorDyadicTimeIndex U j = i+2 := by
    change gridIndex j (gridLevel j (i+1))+1 = i+1+1
    rw [gridIndex_gridLevel j (i+1) (Nat.succ_le_of_lt hi)]
  have hReal : s.q (i+1) = gridReal j i := gridReal_node μ j i hi.le
  have hReal' : s.q (i+2) = gridReal j (i+1) := gridReal_node μ j (i+1) (Nat.succ_le_of_lt hi)
  have hMesh : ((s.q (i+2)).toNNReal:ℝ)-(s.q (i+1)).toNNReal = S := by
    rw [hReal,hReal',Real.coe_toNNReal _ (gridReal_nonneg _ _),Real.coe_toNNReal _ (gridReal_nonneg _ _)]
    exact gridReal_succ_sub j i
  have hHm : Measurable H := measurable_from_prod_countable_left fun σ =>
    (hH σ).mono ((vectorBrownianFiltration n).le _) le_rfl
  have hX : Measurable X := (measurable_dyadicScoreComponent μ β t ht.le l U j).sub
    (measurable_dyadicScoreComponent μ β t ht.le l T j)
  let Z : MarkedSample n → Paper.Overlap × MarkedSample n := fun z => (U,z)
  have hZ : Measurable Z := measurable_const.prodMk measurable_id
  let G := fun p : Paper.Overlap × MarkedSample n => dyadicScoreSourceComponent μ β t ht.le l p.1 j p.2
  have hG : Measurable G := measurable_uncurry_dyadicScoreSourceComponent μ β t ht.le l j
  have hY₀ : Measurable (G ∘ Z) := hG.comp hZ
  have hY : Measurable Y := by simpa only [Function.comp_def,G,Z,Y] using hY₀
  have hBX (z : MarkedSample n) : ‖X z‖ ≤ 6 := (norm_sub_le _ _).trans
    ((add_le_add (dyadicScoreComponent_bound μ β t ht.le l U j z)
      (dyadicScoreComponent_bound μ β t ht.le l T j z)).trans_eq (by norm_num))
  have he (σ : Configuration n) :
      |(∫ z,H (z.1,σ)*markIndicator σ z.2*X z ∂Q)-S*(∫ z,H (z.1,σ)*markIndicator σ z.2*Y z ∂Q)| ≤ E := by
    have hHs : Measurable[vectorBrownianFiltration n (s.q (i+1)).toNNReal] (fun ω => H (ω,σ)) :=
      hReal.symm ▸ hH σ
    have h := dyadic_finiteMarkedScoreComponent_step μ j β t a hβ ht (i+1) (i+2) (by omega)
      (by omega) (fun ω => H (ω,σ)) hHs (fun ω => hHb (ω,σ)) σ l
    unfold X Y
    simp only [dyadicScoreComponent_eq_node,dyadicScoreSourceComponent_eq_node,hT,hU]
    change |(∫ z,H (z.1,σ)*markIndicator σ z.2*
      (finiteMarkedScoreComponent s β t ht.le (i+2) l z-finiteMarkedScoreComponent s β t ht.le (i+1) l z) ∂Q)
      -S*(∫ z,H (z.1,σ)*markIndicator σ z.2*finiteMarkedScoreSourceComponent s β t ht.le (i+2) l z ∂Q)| ≤
      (nodeSquareStepError n β t+nodeSourceMotionBound n β t)*S*Real.sqrt S
    rw [← hMesh]
    exact h
  have h := combine_markedStep Q H X Y hHm hHb hX hY 6 (scoreSourceComponentBound n β t) S E hBX
    (dyadicScoreSourceComponent_bound μ β t ht.le l U j) he
  have hInt (q : Paper.Overlap) : Integrable (fun z => H z*dyadicScoreComponent μ β t ht.le l q j z) Q :=
    Integrable.of_bound (hHm.mul (measurable_dyadicScoreComponent μ β t ht.le l q j)).aestronglyMeasurable 3
      (.of_forall fun z => by
        rw [norm_mul]
        exact (mul_le_mul (hHb z) (dyadicScoreComponent_bound μ β t ht.le l q j z)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have eX : (∫ z, H z*X z ∂Q) = gridTestedScore μ β t a ht.le H l j U-gridTestedScore μ β t a ht.le H l j T := by
    unfold X gridTestedScore
    simp_rw [mul_sub]
    exact integral_sub (hInt U) (hInt T)
  rw [eX] at h
  change _ ≤ (Fintype.card (Configuration n):ℝ)*
    ((nodeSquareStepError n β t+nodeSourceMotionBound n β t)*S*Real.sqrt S) at h
  exact h.trans_eq (by unfold gridScoreError S; ring)

end
end SKSharp.Energy
