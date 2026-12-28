module
public import EnergyFiniteDerivativePairing
public import EnergyEndpointShift
public import QuantitativePaper.VectorGradientComponentCalculus

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

theorem finiteMarked_test_spin (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i ≤ k+2)
    (d : Configuration n → ℝ) (C : ℝ≥0) (hC : ∀ σ, ‖d σ‖ ≤ C)
    (H : VectorDisorderBrownianSample n → ℝ) (A : ℝ≥0) (hA : ∀ ω, ‖H ω‖ ≤ A)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H) :
    (∫ ω, H ω*nodeObservable s β t ht.le d i ω ∂vectorFiniteDisorderTilt s β t a) =
      ∫ z, H z.1*d z.2 ∂vectorFiniteSpinPathLaw s β t a ht.le := by
  have e := finiteMarked_future_pairing s β t a hβ ht i i le_rfl hi (fun _ => 1)
    measurable_const 1 (by simp) d C hC H A hA hH
  have hJ : k+2-i ≤ k+2 := Nat.sub_le ..
  have e' (ω : VectorDisorderBrownianSample n) :
      (∫ z, d z.2 ∂vectorTailPosteriorLaw s β t
        (vectorFiniteJointState s β t ht.le (s.q i).toNNReal ω).1
        (vectorFiniteJointState s β t ht.le (s.q i).toNNReal ω).2 (k+2-i)) =
        nodeObservable s β t ht.le d i ω :=
    integral_vectorTailPosteriorLaw_spin s β t _ _ _ hJ d
  simpa only [one_mul,mul_one,e'] using e.symm

def nodeSpatialComponent (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (i : ℕ) (l : Fin n) (ω : VectorDisorderBrownianSample n) : ℝ :=
  nodeDerivative s β t d i (vectorFiniteJointState s β t ht (s.q i).toNNReal ω)
    (EuclideanSpace.single l 1)

theorem nodeSpatialComponent_past (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (l : Fin n) :
    Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (nodeSpatialComponent s β t ht d i l) :=
  adapted_nodeDerivative_apply s β t ht d hd i _ _

theorem nodeSpatialComponent_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (l : Fin n)
    (ω : VectorDisorderBrownianSample n) : ‖nodeSpatialComponent s β t ht d i l ω‖ ≤ nodeDerivativeBound n := by
  unfold nodeSpatialComponent
  refine ((nodeDerivative s β t d i _).le_opNorm _).trans ?_
  have he : ‖(EuclideanSpace.single l (1:ℝ) : Field n)‖ = 1 := by simp
  rw [he,mul_one]
  exact nodeDerivative_bound s β t d hd i _

theorem nodeSpatialComponent_spin (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (i : ℕ) (l j : Fin n) (ω : VectorDisorderBrownianSample n) :
    nodeSpatialComponent s β t ht (fun σ => Paper.spinSign (σ l)) i j ω =
      (vectorFieldHessian s β t ω.1 (k+2-i)
        (vectorFiniteState s β t ht (s.q i).toNNReal ω) (EuclideanSpace.single j 1)) l := by
  unfold nodeSpatialComponent nodeDerivative vectorFiniteJointState vectorFieldHessian
  simp_rw [vectorBackwardMean_spin, vectorMagnetization_eq_gradient]
  exact fderiv_gradient_component_eq_hessian _
    ((contDiff_vectorRecursion_field s β t ω.1 (k+2-i)).of_le (by simp)) _ _ _

def finiteWeightedResidual (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (z : VectorDisorderBrownianSample n × Configuration n) : Field n :=
  ∑ o : Option (Fin (k+1-i)), vectorTailStieltjesWeight s (k+1-i) o •
    nodeRawResidual s β t ht (i+stieltjesOffset o) z

theorem finiteMarked_nodeScoreSource (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (f d : Configuration n → ℝ) (hf : ∀ σ, |f σ| ≤ 1)
    (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (hi : i < k+2) (y : ℝ) (hy : ‖y‖ ≤ 1)
    (H : VectorDisorderBrownianSample n → ℝ) (hA : ∀ ω, ‖H ω‖ ≤ 1)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H) :
    let P := vectorFiniteDisorderTilt s β t a
    let Q := vectorFiniteSpinPathLaw s β t a ht.le
    let W := nodeObservable s β t ht.le f i
    let U := nodeSpatialComponent s β t ht.le f i
    (∫ ω, H ω*nodeScoreSource s β t ht.le f d i i y ω ∂P) =
      ((1-t)*β^2) * ∫ z, H z.1*d z.2*
        (2*(y-W z.1)*(∑ l,U l z.1*finiteWeightedResidual s β t ht.le i z l) -
          ∑ l,U l z.1^2) ∂Q := by
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let Q := vectorFiniteSpinPathLaw (n:=n) s β t a ht.le
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability s β t a ht.le
  let W := nodeObservable s β t ht.le f i
  let V := nodeObservable s β t ht.le d i
  let U := nodeSpatialComponent s β t ht.le f i
  let D := nodeSpatialComponent s β t ht.le d i
  let L := nodeDerivativeBound n
  let r := (s.q i).toNNReal
  let c := (1-t)*β^2
  let H₁ := fun l ω => H ω*(2*(y-W ω)*U l ω)
  let H₂ := fun ω => H ω*(∑ l,U l ω^2)
  let S := finiteWeightedResidual (n:=n) s β t ht.le i
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)
  have hL : 0 ≤ L := by unfold L nodeDerivativeBound; positivity
  have hU := nodeSpatialComponent_past s β t ht.le f hf i
  have hD := nodeSpatialComponent_past s β t ht.le d hd i
  have hUb := nodeSpatialComponent_bound s β t ht.le f hf i
  have hDb := nodeSpatialComponent_bound s β t ht.le d hd i
  have hW := adapted_nodeObservable s β t ht.le f i
  have hV := adapted_nodeObservable s β t ht.le d i
  have hVb := nodeObservable_bound s β t ht.le d hd i
  have hWb := nodeObservable_bound s β t ht.le f hf i
  have hHm : Measurable H := hH.mono ((vectorBrownianFiltration n).le _) le_rfl
  have hH₁ (l : Fin n) : Measurable[vectorBrownianFiltration n r] (H₁ l) :=
    hH.mul ((measurable_const.mul (measurable_const.sub hW)).mul (hU l))
  have hH₂ : Measurable[vectorBrownianFiltration n r] H₂ :=
    hH.mul (Finset.measurable_sum _ fun l _ => (hU l).pow_const 2)
  have hH₁b (l : Fin n) (ω : VectorDisorderBrownianSample n) : ‖H₁ l ω‖ ≤ 4*L := by
    have he : ‖y-W ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hy,hWb ω])
    unfold H₁
    simp only [norm_mul,Real.norm_ofNat]
    exact (mul_le_mul (hA ω) (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
      (hUb l ω) (norm_nonneg _) (by norm_num)) (by positivity) zero_le_one).trans_eq (by ring)
  have hH₂b (ω : VectorDisorderBrownianSample n) : ‖H₂ ω‖ ≤ (n:ℝ)*L^2 := by
    unfold H₂
    rw [norm_mul]
    have he : ‖∑l, U l ω^2‖ ≤ (n:ℝ)*L^2 := by
      calc
        _ ≤ ∑ l, ‖U l ω^2‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, L^2 := Finset.sum_le_sum fun l _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hUb l ω) 2
        _ = _ := by simp
    exact (mul_le_mul (hA ω) he (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hOff (o : Option (Fin (k+1-i))) : i+stieltjesOffset o ≤ k+2 := by
    cases o with
    | none => simp only [stieltjesOffset,add_zero]; omega
    | some o =>
      have h := o.isLt
      dsimp only [stieltjesOffset]
      omega
  have hiN : (k+1-i)+1 ≤ k+2 := by omega
  have hSm (l : Fin n) : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => S z l) := by
    unfold S finiteWeightedResidual
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
    apply Finset.measurable_sum
    intro o _
    apply measurable_const.mul
    let r' := i+stieltjesOffset o
    have hX : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n =>
        vectorFiniteJointState s β t ht.le (s.q r').toNNReal z.1) :=
      (measurable_vectorFiniteJointState s β t ht.le _).comp measurable_fst
    have hR : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n =>
        nodeRawMean s β t r' (vectorFiniteJointState s β t ht.le (s.q r').toNNReal z.1) l) :=
      (EuclideanSpace.proj l).continuous.measurable.comp ((measurable_nodeRawMean s β t r').comp hX)
    exact ((measurable_of_finite fun σ : Configuration n => spinVector σ l).comp
      measurable_snd).sub hR
  have hSb (l : Fin n) (z : VectorDisorderBrownianSample n × Configuration n) : ‖S z l‖ ≤ 2 := by
    let w := vectorTailStieltjesWeight s (k+1-i)
    have hw : ∀ o, 0 ≤ w o := vectorTailStieltjesWeight_nonneg s _ hiN
    have he : ∑ o, w o = 1 := vectorTailStieltjesWeight_sum s _ hiN
    unfold S finiteWeightedResidual
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∑ o, ‖w o*nodeRawResidual s β t ht.le (i+stieltjesOffset o) z l‖ := norm_sum_le _ _
      _ ≤ ∑ o, w o*2 := Finset.sum_le_sum fun o _ => by
        rw [norm_mul,Real.norm_of_nonneg (hw o)]
        apply mul_le_mul_of_nonneg_left _ (hw o)
        let r' := i+stieltjesOffset o
        let X := vectorFiniteJointState s β t ht.le (s.q r').toNNReal z.1
        change ‖spinVector z.2 l-nodeRawMean s β t r' X l‖ ≤ 2
        have hspin : ‖spinVector z.2 l‖ = 1 := Paper.abs_spinSign _
        exact ((norm_sub_le _ _).trans (add_le_add hspin.le
          (nodeRawMean_component_bound s β t r' X l))).trans_eq (by norm_num)
      _ = 2 := by rw [← Finset.sum_mul,he,one_mul]
  have hp₁ (l : Fin n) : Integrable (fun ω => H₁ l ω*D l ω) P := by
    have hm := ((hH₁ l).mul (hD l)).mono ((vectorBrownianFiltration n).le r) le_rfl
    refine Integrable.of_bound hm.aestronglyMeasurable (4*L^2) (.of_forall fun ω => ?_)
    change ‖H₁ l ω*D l ω‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hH₁b l ω) (hDb l ω) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hp₂ : Integrable (fun ω => H₂ ω*V ω) P := by
    have hm := (hH₂.mul hV).mono ((vectorBrownianFiltration n).le r) le_rfl
    refine Integrable.of_bound hm.aestronglyMeasurable ((n:ℝ)*L^2) (.of_forall fun ω => ?_)
    change ‖H₂ ω*V ω‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hH₂b ω) (hVb ω) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hq₁ (l : Fin n) : Integrable (fun z => H₁ l z.1*d z.2*S z l) Q := by
    have hm₁ : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => H₁ l z.1) :=
      ((hH₁ l).mono ((vectorBrownianFiltration n).le r) le_rfl).comp measurable_fst
    have hm₂ : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => d z.2) :=
      (measurable_of_finite d).comp measurable_snd
    exact Integrable.of_bound ((hm₁.mul hm₂).mul (hSm l)).aestronglyMeasurable (8*L)
      (.of_forall fun z => by
        simp only [norm_mul]
        exact (mul_le_mul (mul_le_mul (hH₁b l z.1) (hd z.2)
          (abs_nonneg _) (by positivity)) (hSb l z) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hq₂ : Integrable (fun z => H₂ z.1*d z.2) Q := by
    have hm₁ : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => H₂ z.1) :=
      (hH₂.mono ((vectorBrownianFiltration n).le r) le_rfl).comp measurable_fst
    have hm₂ : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => d z.2) :=
      (measurable_of_finite d).comp measurable_snd
    exact Integrable.of_bound (hm₁.mul hm₂).aestronglyMeasurable ((n:ℝ)*L^2)
      (.of_forall fun z => by
        rw [norm_mul]
        exact (mul_le_mul (hH₂b z.1) (hd z.2) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
  have e1 (l : Fin n) : (∫ ω, H₁ l ω*D l ω ∂P) = ∫ z,H₁ l z.1*d z.2*S z l ∂Q := by
    have he := finite_nodeDerivative_pairing s β t a hβ ht i hi d l 1 hd (H₁ l)
      (4*L).toNNReal
      (fun ω => (hH₁b l ω).trans_eq (Real.coe_toNNReal _ (by positivity)).symm) (hH₁ l)
    simpa only [D,nodeSpatialComponent,S,finiteWeightedResidual,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
      using he
  have e2 : (∫ ω, H₂ ω*V ω ∂P) = ∫ z,H₂ z.1*d z.2 ∂Q :=
    finiteMarked_test_spin s β t a hβ ht i hi.le d 1 hd H₂ ((n:ℝ)*L^2).toNNReal
      (fun ω => (hH₂b ω).trans_eq (Real.coe_toNNReal _ (by positivity)).symm) hH₂
  have eL (ω : VectorDisorderBrownianSample n) :
      H ω*nodeScoreSource s β t ht.le f d i i y ω =
        c*((∑ l, H₁ l ω*D l ω)-H₂ ω*V ω) := by
    let σ := Real.sqrt c
    change H ω*(2*(y-W ω)*(∑ l,(σ*D l ω)*(σ*U l ω))-
      V ω*(∑ l,(σ*U l ω)*(σ*U l ω))) = _
    have hsum (F G : Fin n → ℝ) :
        (∑ l,(σ*F l)*(σ*G l)) = c*(∑ l,F l*G l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show (σ*F l)*(σ*G l)=σ^2*(F l*G l) by ring,
        show σ^2=c from Real.sq_sqrt hc]
    rw [hsum,hsum]
    have he : (∑ l,H₁ l ω*D l ω) = H ω*(2*(y-W ω))*(∑ l,D l ω*U l ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [H₁]; ring
    rw [he]
    simp only [H₂]
    simp_rw [pow_two]
    ring
  have eR (z : VectorDisorderBrownianSample n × Configuration n) :
      H z.1*d z.2*(2*(y-W z.1)*(∑ l,U l z.1*S z l) - ∑ l,U l z.1^2) =
        (∑ l,H₁ l z.1*d z.2*S z l)-H₂ z.1*d z.2 := by
    have he : (∑ l,H₁ l z.1*d z.2*S z l) =
        H z.1*d z.2*(2*(y-W z.1))*(∑ l,U l z.1*S z l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [H₁]; ring
    rw [he]
    simp only [H₂]
    ring
  change (∫ ω,H ω*nodeScoreSource s β t ht.le f d i i y ω ∂P) =
    c*∫ z,H z.1*d z.2*(2*(y-W z.1)*(∑ l,U l z.1*S z l)-∑ l,U l z.1^2) ∂Q
  simp_rw [eL,eR]
  rw [integral_const_mul,integral_sub (integrable_finsetSum _ (fun l _ => hp₁ l)) hp₂,
    integral_sub (integrable_finsetSum _ (fun l _ => hq₁ l)) hq₂,
    integral_finsetSum _ (fun l _ => hp₁ l),
    integral_finsetSum _ (fun l _ => hq₁ l),e2]
  simp_rw [e1]

end
end SKSharp.Energy
