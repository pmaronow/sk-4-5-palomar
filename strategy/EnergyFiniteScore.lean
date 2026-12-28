module
public import EnergyMarkedNode
public import EnergyRightEndpoint

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def markIndicator (σ : Configuration n) (τ : Configuration n) : ℝ := if τ = σ then 1 else 0

theorem markIndicator_nonneg (σ τ : Configuration n) : 0 ≤ markIndicator σ τ := by
  unfold markIndicator
  split <;> norm_num

theorem markIndicator_bound (σ τ : Configuration n) : ‖markIndicator σ τ‖ ≤ 1 := by
  unfold markIndicator
  split <;> norm_num

def finiteNodeMean (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (ω : VectorDisorderBrownianSample n) : Field n :=
  nodeRawMean s β t i (vectorFiniteJointState s β t ht (s.q i).toNNReal ω)

def finiteNodeHessian (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (ω : VectorDisorderBrownianSample n) : Field n →L[ℝ] Field n :=
  vectorFieldHessian s β t ω.1 (k+2-i) (vectorFiniteState s β t ht (s.q i).toNNReal ω)

def finiteMarkedScoreComponent (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ) (l : Fin n)
    (z : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  2 * finiteNodeMean s β t ht i z.1 l * spinVector z.2 l-
    (finiteNodeMean s β t ht i z.1 l)^2

def finiteMarkedScoreSourceComponent (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ) (l : Fin n)
    (z : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  let D := finiteNodeHessian s β t ht i z.1
  let R := nodeRawResidual s β t ht i z
  let S := finiteWeightedResidual s β t ht i z
  ((1-t)*β^2) * (2*R l*(D S) l - ∑ j : Fin n, (D (EuclideanSpace.single j 1) l)^2)

theorem finiteNodeMean_eq_nodeObservable_spin (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (i : ℕ) (l : Fin n) (ω : VectorDisorderBrownianSample n) :
    finiteNodeMean s β t ht i ω l =
      nodeObservable s β t ht (fun σ => Paper.spinSign (σ l)) i ω :=
  (vectorBackwardMean_spin s β t i _ l).symm

theorem finiteMarkedScoreComponent_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (l : Fin n) (z : VectorDisorderBrownianSample n × Configuration n) :
    ‖finiteMarkedScoreComponent s β t ht i l z‖ ≤ 3 := by
  have h := nodeRawMean_component_bound s β t i
    (vectorFiniteJointState s β t ht (s.q i).toNNReal z.1) l
  have hspin : ‖spinVector z.2 l‖ = 1 := Paper.abs_spinSign _
  unfold finiteMarkedScoreComponent
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Real.norm_ofNat,hspin,mul_one,norm_pow]
  change ‖finiteNodeMean s β t ht i z.1 l‖ ≤ 1 at h
  calc
    _ ≤ 2*(1:ℝ) + (1:ℝ)^2 := add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
    _ = 3 := by norm_num

theorem finiteMarkedScoreComponent_meas_at (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (i : ℕ) (l : Fin n) (σ : Configuration n) :
    Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (fun ω =>
      finiteMarkedScoreComponent s β t ht i l (ω,σ)) := by
  have hx := adapted_nodeObservable s β t ht (fun σ : Configuration n => Paper.spinSign (σ l)) i
  simp_rw [finiteMarkedScoreComponent,finiteNodeMean_eq_nodeObservable_spin]
  exact ((measurable_const.mul hx).mul measurable_const).sub (hx.pow_const 2)

theorem sum_fieldHessian_components (D : Field n →L[ℝ] Field n) (v : Field n) (l : Fin n) :
    ∑ j : Fin n, (D (EuclideanSpace.single j 1)) l * v j = (D v) l := by
  have he : (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v := by
    apply PiLp.ext
    intro l
    change (EuclideanSpace.proj l) (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v l
    rw [map_sum]
    simp
  conv_rhs => rw [← he]
  rw [map_sum]
  change _ = (EuclideanSpace.proj l) (∑ j : Fin n, D (v j • EuclideanSpace.single j 1))
  rw [map_sum]
  simp [mul_comm]

theorem dyadic_finiteMarkedScoreComponent_step (μ : Paper.ParisiMeasure) (j : ℕ) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (i u : ℕ) (hi : i ≤ u) (hu : u < vectorDyadicIndex j+3)
    (H : VectorDisorderBrownianSample n → ℝ)
    (hH : Measurable[vectorBrownianFiltration n
      ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i).toNNReal] H)
    (hHb : ∀ ω, ‖H ω‖ ≤ 1) (σ : Configuration n) (l : Fin n) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let Q := vectorFiniteSpinPathLaw s β t a ht.le
    let h := ((s.q u).toNNReal:ℝ)-(s.q i).toNNReal
    |(∫ z, H z.1*markIndicator σ z.2*
      (finiteMarkedScoreComponent s β t ht.le u l z-finiteMarkedScoreComponent s β t ht.le i l z) ∂Q)
      -h*(∫ z,H z.1*markIndicator σ z.2*finiteMarkedScoreSourceComponent s β t ht.le u l z ∂Q)| ≤
      (nodeSquareStepError n β t+nodeSourceMotionBound n β t)*h*Real.sqrt h := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let Q := vectorFiniteSpinPathLaw (n:=n) s β t a ht.le
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability s β t a ht.le
  let f := fun τ : Configuration n => Paper.spinSign (τ l)
  let d := markIndicator σ
  let X := fun r => nodeObservable s β t ht.le f r
  let W := fun r => nodeObservable s β t ht.le d r
  let y := spinVector σ l
  let F := fun r => finiteMarkedScoreComponent s β t ht.le r l
  let G := finiteMarkedScoreSourceComponent s β t ht.le u l
  let h := ((s.q u).toNNReal:ℝ)-(s.q i).toNNReal
  have hd (τ : Configuration n) : |d τ| ≤ 1 := markIndicator_bound σ τ
  have hf (τ : Configuration n) : |f τ| ≤ 1 := (Paper.abs_spinSign _).le
  have hy : ‖y‖ ≤ 1 := hf σ
  have hmH : Measurable H := hH.mono ((vectorBrownianFiltration n).le _) le_rfl
  have eF (r : ℕ) (ω : VectorDisorderBrownianSample n) : F r (ω,σ) = 2*X r ω*y-X r ω^2 := by
    unfold F finiteMarkedScoreComponent
    rw [finiteNodeMean_eq_nodeObservable_spin]
  have hFilter (r : ℕ) (hir : i ≤ r) (hr : r ≤ u) :
      Measurable[vectorBrownianFiltration n (s.q r).toNNReal] H :=
    hH.mono ((vectorBrownianFiltration n).mono
      (Real.toNNReal_mono (s.q_mono' r (hr.trans hu.le) i hir))) le_rfl
  have eTest (r : ℕ) (hir : i ≤ r) (hr : r ≤ u) :
      (∫ ω, H ω*(W r ω*(2*X r ω*y-X r ω^2)) ∂P) =
        ∫ z, H z.1*d z.2*F r z ∂Q := by
    let H' := fun ω => H ω*F r (ω,σ)
    have hH' : Measurable[vectorBrownianFiltration n (s.q r).toNNReal] H' :=
      (hFilter r hir hr).mul (finiteMarkedScoreComponent_meas_at s β t ht.le r l σ)
    have hb (ω : VectorDisorderBrownianSample n) : ‖H' ω‖ ≤ (3:ℝ≥0) := by
      unfold H'
      rw [norm_mul]
      exact (mul_le_mul (hHb ω) (finiteMarkedScoreComponent_bound s β t ht.le r l (ω,σ))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 3)
    have he := finiteMarked_test_spin s β t a hβ ht r (hr.trans hu.le) d 1 hd H' 3 hb hH'
    have e1 (ω : VectorDisorderBrownianSample n) :
        H ω*(W r ω*(2*X r ω*y-X r ω^2)) = H' ω*W r ω := by
      unfold H'
      rw [eF]
      ring
    have e2 (z : VectorDisorderBrownianSample n × Configuration n) :
        H' z.1*d z.2=H z.1*d z.2*F r z := by
      rcases z with ⟨ω,τ⟩
      by_cases hτ : τ=σ
      · subst τ
        simp only [H',d,markIndicator,ite_true,mul_one]
      · simp only [d,markIndicator,ite_eq_right hτ,mul_zero,zero_mul]
    simp only [e1,← e2]
    exact he
  have eSource : (∫ ω,H ω*nodeScoreSource s β t ht.le f d u u y ω ∂P) =
      ∫ z,H z.1*d z.2*G z ∂Q := by
    have e := finiteMarked_nodeScoreSource s β t a hβ ht f d hf hd u hu y hy H hHb (hFilter u hi le_rfl)
    rw [e]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by
      rcases z with ⟨ω,τ⟩
      by_cases hz : τ=σ
      · subst τ
        let A := finiteNodeHessian s β t ht.le u ω
        let S := finiteWeightedResidual s β t ht.le u (ω,σ)
        have hComp (j : Fin n) : nodeSpatialComponent s β t ht.le f u j ω =
            (A (EuclideanSpace.single j 1)) l :=
          nodeSpatialComponent_spin s β t ht.le u l j ω
        simp only [G,finiteMarkedScoreSourceComponent,hComp]
        rw [sum_fieldHessian_components A S l]
        have eR : nodeRawResidual s β t ht.le u (ω,σ) l = y-X u ω := by
          change spinVector σ l-finiteNodeMean s β t ht.le u ω l = _
          rw [finiteNodeMean_eq_nodeObservable_spin]
        rw [eR]
        change (1-t)*β^2*(H ω*d σ*(2*(y-X u ω)*(A S) l - ∑ j,(A (EuclideanSpace.single j 1) l)^2)) =
          H ω*d σ*((1-t)*β^2*(2*(y-X u ω)*(A S) l - ∑ j,(A (EuclideanSpace.single j 1) l)^2))
        ring
      · simp only [d,markIndicator,ite_eq_right hz,mul_zero,zero_mul]
  have hiP (r : ℕ) : Integrable (fun ω => H ω * (W r ω*(2*X r ω*y-X r ω^2))) P := by
    have hX := (adapted_nodeObservable s β t ht.le f r).mono ((vectorBrownianFiltration n).le _) le_rfl
    have hW := (adapted_nodeObservable s β t ht.le d r).mono ((vectorBrownianFiltration n).le _) le_rfl
    have hM : Measurable (fun ω => H ω*(W r ω*(2*X r ω*y-X r ω^2))) :=
      hmH.mul (hW.mul (((measurable_const.mul hX).mul measurable_const).sub (hX.pow_const 2)))
    refine Integrable.of_bound hM.aestronglyMeasurable 3 (.of_forall fun ω => ?_)
    rw [← eF]
    simp only [norm_mul]
    exact (mul_le_mul (hHb ω) (mul_le_mul (nodeObservable_bound s β t ht.le d hd r ω)
      (finiteMarkedScoreComponent_bound s β t ht.le r l (ω,σ)) (norm_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (by norm_num)
  have hiQ (r : ℕ) : Integrable (fun z => H z.1*d z.2*F r z) Q := by
    have hM : Measurable (F r) := measurable_from_prod_countable_left fun τ =>
      (finiteMarkedScoreComponent_meas_at s β t ht.le r l τ).mono ((vectorBrownianFiltration n).le _) le_rfl
    have hGm := ((hmH.comp measurable_fst).mul ((measurable_of_finite d).comp measurable_snd)).mul hM
    refine Integrable.of_bound hGm.aestronglyMeasurable 3 (.of_forall fun z => ?_)
    simp only [norm_mul]
    exact (mul_le_mul (mul_le_mul (hHb z.1) (hd z.2) (abs_nonneg _) zero_le_one)
      (finiteMarkedScoreComponent_bound s β t ht.le r l z) (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have eΔ : (∫ z, H z.1*d z.2*(F u z-F i z) ∂Q) =
      ∫ ω, H ω * (W u ω*(2*X u ω*y-X u ω^2)-W i ω*(2*X i ω*y-X i ω^2)) ∂P := by
    calc
      _ = ∫ z, H z.1*d z.2*F u z-H z.1*d z.2*F i z ∂Q :=
        integral_congr_ae (.of_forall fun z => mul_sub _ _ _)
      _ = _ := by
        rw [integral_sub (hiQ u) (hiQ i),← eTest u hi le_rfl,← eTest i le_rfl hi,
          ← integral_sub (hiP u) (hiP i)]
        exact integral_congr_ae (.of_forall fun ω => (mul_sub _ _ _).symm)
  change |(∫ z, H z.1*d z.2*(F u z-F i z) ∂Q) - h*(∫ z,H z.1*d z.2*G z ∂Q)| ≤ _
  rw [eΔ,← eSource]
  exact dyadic_markedSquare_right_approx μ j β t a hβ ht f d hf hd i u hi hu.le H hH hHb y hy

end
end SKSharp.Energy
