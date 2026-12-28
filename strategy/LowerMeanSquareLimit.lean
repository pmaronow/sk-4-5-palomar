module
public import LowerMeanSquareMarked
public import EnergyQuadratic
public import QuantitativePaper.VectorMeasureLoewner
public import QuantitativePaper.VectorDyadicMovingHessianEnergy
public import QuantitativePaper.VectorMeasureHessianAdaptation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace Topology
namespace SKSharp.LowerMeanSquare
noncomputable section

set_option maxHeartbeats 1400000
variable {n : ℕ}

def measureScore (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ℝ :=
  ‖vectorMeasureSpinMean μ β t ht q ω‖^2 / (n:ℝ)

def measureBudget (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ℝ :=
  vectorMeasureHessianQuadratic μ β t ht q (vectorMeasureSpinMean μ β t ht q ω) ω / (n:ℝ)^2

theorem measureBudget_nonneg (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    0 ≤ measureBudget μ β t ht q ω :=
  div_nonneg (vectorMeasureHessianQuadratic_nonneg _ _ _ _ _ _ _) (sq_nonneg _)

theorem measureBudget_covariance_le (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap) :
    ∀ᵐ ω ∂vectorMeasureDisorderTilt (n:=n) μ β t a,
      measureBudget μ β t ht.le q ω ≤
        vectorMeasureCovarianceQuadratic μ β t a ht.le q ω (vectorMeasureSpinMean μ β t ht.le q ω) /
          (n:ℝ)^2 := by
  filter_upwards [vectorMeasureHessian_covariance_all_directions (n:=n) μ β t a hβ ht q] with ω hω
  exact div_le_div_of_nonneg_right (hω _).2 (sq_nonneg _)

private theorem finiteInsert_measurable {k : ℕ} (s : SpinGlass.Targets.RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n =>
      (x.1,(x.2.1,vectorFiniteState s β t ht (x.1:ℝ).toNNReal x.2))) := by
  have hc : Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n =>
      ((x.1:ℝ).toNNReal,x.2)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_subtype_coe).comp measurable_fst).prodMk
      measurable_snd
  have hX := (measurable_uncurry_vectorFiniteState (n:=n) s β t ht).comp hc
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hX)

private theorem finiteGradient_measurable {k : ℕ} (s : SpinGlass.Targets.RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n => finiteGradient s β t ht x.1 x.2) := by
  have hg := (measurable_vectorFiniteTailGradient (n:=n) s β t).comp
    (finiteInsert_measurable (n:=n) s β t ht)
  simpa only [Function.comp_def,finiteGradient] using hg

theorem measurable_finiteScore {k : ℕ} (s : SpinGlass.Targets.RSBScheme k) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n => finiteScore s β t ht x.1 x.2) := by
  unfold finiteScore
  exact (((finiteGradient_measurable (n:=n) s β t ht).norm.pow_const (2:ℕ)).div_const _)

theorem measurable_finiteBudget {k : ℕ} (s : SpinGlass.Targets.RSBScheme k) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n => finiteBudget s β t ht x.1 x.2) := by
  let Ω := Paper.Overlap × VectorDisorderBrownianSample n
  let H (x : Ω) := finiteHessian s β t ht x.1 x.2
  let v (x : Ω) := finiteGradient s β t ht x.1 x.2
  have hH (j l : Fin n) : Measurable (fun x : Ω => H x (EuclideanSpace.single j 1) l) := by
    have he := (measurable_vectorFiniteTailHessian_entry s β t j l).comp
      (finiteInsert_measurable (n:=n) s β t ht)
    simpa only [H,finiteHessian,Function.comp_def] using he
  have hv : Measurable v := finiteGradient_measurable s β t ht
  exact (Energy.measurable_quadratic_entries hH hv).div_const _

theorem measurable_measureScore (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n => measureScore μ β t ht x.1 x.2) := by
  unfold measureScore
  exact (((measurable_uncurry_vectorMeasureSpinMean (n:=n) μ β t ht).norm.pow_const (2:ℕ)).div_const _)

theorem measurable_measureBudget (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n => measureBudget μ β t ht x.1 x.2) := by
  have hc : Measurable (fun x : Paper.Overlap × VectorDisorderBrownianSample n =>
      ((x.1:ℝ).toNNReal,x.2)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_subtype_coe).comp measurable_fst).prodMk
      measurable_snd
  have hX := (measurable_uncurry_vectorMeasureState (n:=n) μ β t ht).comp hc
  have hH := (continuous_vectorMeasureHessian (n:=n) μ β t ht).measurable.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hX))
  exact (Energy.continuous_quadratic.measurable.comp
    (hH.prodMk (measurable_uncurry_vectorMeasureSpinMean μ β t ht))).div_const _

private theorem score_bound (hn : 0 < n) (v : Field n) (hv : ‖v‖ ≤ Real.sqrt (n:ℝ)) :
    ‖‖v‖^2/(n:ℝ)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_one₀ (by positivity)).mpr ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mp hv)

private theorem budget_bound (hn : 0 < n) (H : Field n →L[ℝ] Field n) (v : Field n)
    (hH : ‖H‖ ≤ (n:ℝ)) (hv : ‖v‖ ≤ Real.sqrt (n:ℝ)) :
    ‖Energy.quadratic H v / (n:ℝ)^2‖ ≤ 1 := by
  rw [norm_div,Real.norm_of_nonneg (sq_nonneg (n:ℝ))]
  apply (div_le_one₀ (by positivity)).mpr
  exact (Energy.norm_quadratic H v).trans
    ((mul_le_mul hH ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mp hv)
      (sq_nonneg _) (Nat.cast_nonneg n)).trans_eq (by ring))

private theorem measureGradient_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    ‖vectorMeasureSpinMean μ β t ht q ω‖ ≤ Real.sqrt (n:ℝ) :=
  (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mpr
    (norm_sq_le_dimension_of_components _ (vectorMeasureSpinMean_component_bound μ β t ht q ω))

theorem measureScore_bound (hn : 0 < n) (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ‖measureScore μ β t ht q ω‖ ≤ 1 :=
  score_bound hn _ (measureGradient_bound μ β t ht q ω)

theorem measureBudget_bound (hn : 0 < n) (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ‖measureBudget μ β t ht q ω‖ ≤ 1 :=
  budget_bound hn _ _ (norm_vectorMeasureHessian_le μ β t ht q ω.1 _)
    (measureGradient_bound μ β t ht q ω)

theorem finiteScore_bound {k : ℕ} (hn : 0 < n) (s : SpinGlass.Targets.RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    ‖finiteScore s β t ht q ω‖ ≤ 1 :=
  score_bound hn _ (norm_vectorFiniteTailGradient_le s β t q ω.1 _)

theorem finiteBudget_bound {k : ℕ} (hn : 0 < n) (s : SpinGlass.Targets.RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    ‖finiteBudget s β t ht q ω‖ ≤ 1 :=
  budget_bound hn _ _ (norm_vectorFiniteTailHessian_le s β t q ω.1 _)
    (norm_vectorFiniteTailGradient_le s β t q ω.1 _)

private theorem tendsto_finiteScore (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    Tendsto (fun j => finiteScore (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
      (Paper.parisiGridRound (vectorDyadicIndex j) q) ω) atTop (𝓝 (measureScore μ β t ht q ω)) :=
  ((tendsto_vectorDyadicSpinMean μ β t ht q ω).norm.pow 2).div_const _

private theorem tendsto_finiteBudget (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    Tendsto (fun j => finiteBudget (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
      (Paper.parisiGridRound (vectorDyadicIndex j) q) ω) atTop (𝓝 (measureBudget μ β t ht q ω)) :=
  ((Energy.continuous_quadratic.tendsto _).comp
    ((tendsto_vectorDyadicMovingHessian μ β t ht q ω).prodMk_nhds
      (tendsto_vectorDyadicSpinMean μ β t ht q ω))).div_const _

private def profileAverage {Ω : Type*} (μ : Paper.ParisiMeasure) (a : ℝ)
    (f : Paper.Overlap → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ q, f q ω ∂parisiFreeMeasure μ a

private theorem measurable_profileAverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Paper.ParisiMeasure) (a : ℝ) {f : Paper.Overlap → Ω → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (profileAverage μ a f) :=
  hf.stronglyMeasurable.integral_prod_left'.measurable

private def weightedGridAverage {Ω : Type*} (μ : Paper.ParisiMeasure) (a : ℝ)
    (κ : Paper.Overlap → ℝ) (f : ℕ → Paper.Overlap → Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  profileAverage μ a (fun q ω =>
    κ (Paper.parisiGridRound (vectorDyadicIndex j) q) * f j (Paper.parisiGridRound (vectorDyadicIndex j) q) ω)

private theorem measurable_weightedGridAverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Paper.ParisiMeasure) (a : ℝ) (κ : Paper.Overlap → ℝ) (hκ : Measurable κ)
    (f : ℕ → Paper.Overlap → Ω → ℝ) (hf : ∀ j, Measurable (Function.uncurry (f j))) (j : ℕ) :
    Measurable (weightedGridAverage μ a κ f j) := by
  let R := Paper.parisiGridRound (vectorDyadicIndex j)
  have hR : Measurable R := Paper.measurable_parisiGridRound _
  apply measurable_profileAverage
  exact ((hκ.comp hR).comp measurable_fst).mul ((hf j).comp
    ((hR.comp measurable_fst).prodMk measurable_snd))

private theorem tendsto_weightedGridAverage {Ω : Type*}
    [MeasurableSpace Ω] (μ : Paper.ParisiMeasure) (a : ℝ)
    (κ : Paper.Overlap → ℝ) (hκ : Continuous κ) {K : ℝ} (hK : ∀ q, ‖κ q‖ ≤ K)
    (f : ℕ → Paper.Overlap → Ω → ℝ) (g : Paper.Overlap → Ω → ℝ)
    (hf : ∀ j, Measurable (Function.uncurry (f j)))
    (hB : ∀ j q ω, ‖f j q ω‖ ≤ 1)
    (ht : ∀ q ω, Tendsto (fun j => f j (Paper.parisiGridRound (vectorDyadicIndex j) q) ω)
      atTop (𝓝 (g q ω))) (ω : Ω) :
    Tendsto (fun j => weightedGridAverage μ a κ f j ω) atTop
      (𝓝 (profileAverage μ a (fun q v => κ q*g q v) ω)) := by
  unfold weightedGridAverage profileAverage
  apply tendsto_integral_of_dominated_convergence (fun _ => K)
  · intro j
    let R := Paper.parisiGridRound (vectorDyadicIndex j)
    have hR : Measurable R := Paper.measurable_parisiGridRound _
    exact ((hκ.measurable.comp hR).mul ((hf j).comp (hR.prodMk measurable_const))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact .of_forall fun q => by
      rw [norm_mul]
      exact (mul_le_mul (hK _) (hB j _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK q))).trans_eq
        (mul_one _)
  · exact .of_forall fun q =>
      ((hκ.tendsto q).comp ((Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex)).mul (ht q ω)

theorem measureMeanSquarePowerVariance (hn : 0 < n) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a)
    (κ : Paper.Overlap → ℝ) (hκ : Continuous κ) (c : ℝ) (m : ℕ) :
    let P := vectorMeasureSpinPathLaw μ β t a ht.le
    let F := fun p : VectorDisorderBrownianSample n × Configuration n =>
      (∫ q, κ q*measureScore μ β t ht.le q p.1 ∂parisiFreeMeasure μ a) - c
    let G := fun p : VectorDisorderBrownianSample n × Configuration n =>
      4 * ∫ q, κ q^2*measureBudget μ β t ht.le q p.1 ∂parisiFreeMeasure μ a
    variance (fun p => (F p)^(m+1)) P ≤ ∫ p, (((m:ℝ)+1)*(F p)^m)^2*G p ∂P := by
  let Ω := VectorDisorderBrownianSample n
  let s := fun j => Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let f := fun j => finiteScore (n:=n) (s j) β t ht.le
  let g := fun j => finiteBudget (n:=n) (s j) β t ht.le
  let F' := fun ω : Ω => profileAverage μ a (fun q ω => κ q * measureScore μ β t ht.le q ω) ω
  let G' := fun ω : Ω => profileAverage μ a (fun q ω => κ q^2 * measureBudget μ β t ht.le q ω) ω
  let Fj := fun j => weightedGridAverage μ a κ f j
  let Gj := fun j => weightedGridAverage μ a (fun q => κ q^2) g j
  obtain ⟨K,hK⟩ := (isCompact_univ.image hκ.norm).bddAbove
  have hKb (q : Paper.Overlap) : ‖κ q‖ ≤ K := hK (mem_image_of_mem _ (mem_univ _))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKb zeroOverlap)
  have hpow (q : Paper.Overlap) : ‖κ q^2‖ ≤ K^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKb _) _
  have hnorm {u : Paper.Overlap → Ω → ℝ} {a' : Paper.Overlap → ℝ} {A : ℝ}
      (hA : 0 ≤ A) (ha' : ∀ q, ‖a' q‖ ≤ A) (hu : ∀ q ω, ‖u q ω‖ ≤ 1) (ω : Ω) :
      ‖profileAverage μ a (fun q ω => a' q*u q ω) ω‖ ≤ A := by
    apply Energy.markedIntegral_bound μ a ha _ _ hA
    intro q
    rw [norm_mul]
    exact (mul_le_mul (ha' _) (hu _ _) (norm_nonneg _) hA).trans_eq (mul_one _)
  have hF : Measurable F' := measurable_profileAverage μ a
    ((hκ.measurable.comp measurable_fst).mul (measurable_measureScore μ β t ht.le))
  have hG : Measurable G' := measurable_profileAverage μ a
    (((hκ.measurable.comp measurable_fst).pow_const 2).mul (measurable_measureBudget μ β t ht.le))
  have hf j : Measurable (Function.uncurry (f j)) := measurable_finiteScore _ β t ht.le
  have hg j : Measurable (Function.uncurry (g j)) := measurable_finiteBudget _ β t ht.le
  have hlimF := tendsto_weightedGridAverage μ a κ hκ hKb f (measureScore μ β t ht.le)
    hf (fun j => finiteScore_bound hn (s j) β t ht.le) (tendsto_finiteScore μ β t ht.le)
  have hlimG := tendsto_weightedGridAverage μ a (fun q => κ q^2) (hκ.pow 2) hpow g
    (measureBudget μ β t ht.le) hg (fun j => finiteBudget_bound hn (s j) β t ht.le)
    (tendsto_finiteBudget μ β t ht.le)
  exact Energy.markedPowerVariance_limit μ β t a ht.le (fun j p => Fj j p.1-c) (fun j p => 4*Gj j p.1)
    (fun p => F' p.1-c) (fun p => 4*G' p.1)
    (CF := K+‖c‖) (CG := 4*K^2) (by positivity) (by positivity)
    (fun j => ((measurable_weightedGridAverage μ a κ hκ.measurable f hf j).comp measurable_fst).sub_const c)
    (fun j => measurable_const.mul
      ((measurable_weightedGridAverage μ a _ (hκ.measurable.pow_const 2) g hg j).comp measurable_fst))
    ((hF.comp measurable_fst).sub_const c) (measurable_const.mul (hG.comp measurable_fst))
    (fun j p => (norm_sub_le _ _).trans (add_le_add_left
      (hnorm hK0 (fun _ => hKb _) (fun _ => finiteScore_bound hn (s j) β t ht.le _) _) _))
    (fun j p => by
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left
        (hnorm (sq_nonneg _) (fun _ => hpow _) (fun _ => finiteBudget_bound hn (s j) β t ht.le _) _)
        (by norm_num))
    (fun p => (norm_sub_le _ _).trans (add_le_add_left
      (hnorm hK0 hKb (measureScore_bound hn μ β t ht.le) _) _))
    (fun p => by
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left
        (hnorm (sq_nonneg _) hpow (measureBudget_bound hn μ β t ht.le) _) (by norm_num))
    (fun ω _ => (hlimF ω).sub_const c) (fun ω _ => (hlimG ω).const_mul 4) m (by
      intro j
      have ht' := finiteMarkedMeanSquarePowerVariance hn (s j) β t a hβ ht ha.1
        (parisiGridRSBScheme_floor μ a hμ _) (Paper.parisiGridSchemeOverlap_one _) κ c m
      have hfg {u : Paper.Overlap → Ω → ℝ} {a' : Paper.Overlap → ℝ} (ha' : Measurable a')
          (hu : Measurable (Function.uncurry u)) (ω : Ω) :
          (∫ q, a' q*u q ω ∂parisiFreeMeasure (Paper.parisiSchemeMeasure (s j)) a) =
            ∫ q, a' (Paper.parisiGridRound (vectorDyadicIndex j) q) *
              u (Paper.parisiGridRound (vectorDyadicIndex j) q) ω ∂parisiFreeMeasure μ a := by
        rw [FRSB.parisiSchemeMeasure_grid_eq]
        exact integral_parisiFreeMeasure_grid μ a ha hμ _ _
          (ha'.mul (hu.comp (measurable_id.prodMk measurable_const)))
      have heF (ω : Ω) :
          (∫ q, κ q*finiteScore (s j) β t ht.le q ω
            ∂parisiFreeMeasure (Paper.parisiSchemeMeasure (s j)) a) = Fj j ω :=
        hfg hκ.measurable (hf j) ω
      have heG (ω : Ω) :
          (∫ q, κ q^2*finiteBudget (s j) β t ht.le q ω
            ∂parisiFreeMeasure (Paper.parisiSchemeMeasure (s j)) a) = Gj j ω :=
        hfg (hκ.measurable.pow_const 2) (hg j) ω
      dsimp only at ht'
      simp only [heF,heG] at ht'
      exact ht')

end
end SKSharp.LowerMeanSquare
