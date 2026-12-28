module
public import EnergyFiniteResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

private theorem nodeDerivative_eq_tailResidualExpectation (s : RSBScheme k) (β t : ℝ)
    (d : Configuration n → ℝ) {C : ℝ} (hd : ∀ σ, |d σ| ≤ C)
    (i : ℕ) (hi : i < k+2) (x : VectorState n) (l : Fin n) :
    nodeDerivative s β t d i x (EuclideanSpace.single l 1) =
      ∑ o : Option (Fin (k+1-i)), vectorTailStieltjesWeight s (k+1-i) o *
        tailResidualExpectation s β t i (stieltjesOffset o) d l x := by
  let N := k+1-i
  let J := k+2-i
  have hj : J=N+1 := by dsimp [J,N]; omega
  have hN : N+1 ≤ k+2 := by omega
  let Q := vectorTailPosteriorLaw s β t x.1 x.2 J
  let U := fun (o : Option (Fin N)) (z : FiniteHistory (VectorState n) J × Configuration n) =>
    d z.2*tailNodeResidual s β t J (stieltjesOffset o) z l
  let W := vectorTailStieltjesWeight s N
  have hum (o : Option (Fin N)) : Measurable (U o) :=
    ((measurable_of_finite d).comp measurable_snd).mul
      ((EuclideanSpace.proj l).continuous.measurable.comp
        (measurable_tailNodeResidual s β t J (stieltjesOffset o)))
  have hb (o : Option (Fin N)) (z : FiniteHistory (VectorState n) J × Configuration n) :
      ‖U o z‖ ≤ 2*C := by
    change ‖d z.2*tailNodeResidual s β t J (stieltjesOffset o) z l‖ ≤ _
    have h (σ : Configuration n) : ‖spinVector σ l‖ = 1 := Paper.abs_spinSign _
    have h' : ‖tailNodeResidual s β t J (stieltjesOffset o) z l‖ ≤ 2 := by
      let y := z.1 (Fin.ofNat (J+1) (stieltjesOffset o))
      change ‖spinVector z.2 l-(vectorMagnetization s β t y.1 (J-stieltjesOffset o) y.2) l‖ ≤ 2
      exact ((norm_sub_le _ _).trans (add_le_add (h z.2).le
        (vectorMagnetization_component_bound s β t y.1 (J-stieltjesOffset o) y.2 l))).trans_eq (by norm_num)
    rw [norm_mul]
    exact (mul_le_mul (hd z.2) h' (norm_nonneg _) ((abs_nonneg _).trans (hd z.2))).trans_eq
      (mul_comm _ _)
  have hui (o : Option (Fin N)) : Integrable (U o) Q :=
    Integrable.of_bound (hum o).aestronglyMeasurable (2*C) (.of_forall (hb o))
  have e := terminalObservable_spatial_stieltjes s β t x.1 N hN d x.2 (EuclideanSpace.single l 1)
  change fderiv ℝ (vectorConditionalMean s β t x.1 (fun _ => 0) d J 0) x.2 _ =
      ∑ o : Option (Fin N), W o*(∫ z,U o z ∂Q)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun o _ => (hui o).const_mul (W o))]
  have eU : (fun z : FiniteHistory (VectorState n) (N+1) × Configuration n => d z.2 *
      (∑ o : Option (Fin N), W o *
        ⟪tailNodeResidual s β t (N+1) (stieltjesOffset o) z, EuclideanSpace.single l 1⟫_ℝ)) =
        fun z => ∑ o : Option (Fin N), W o *
          (d z.2*tailNodeResidual s β t (N+1) (stieltjesOffset o) z l) := by
    funext z
    simp only [EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [eU] at e
  unfold U Q
  rw [hj]
  exact e

theorem finite_nodeDerivative_pairing (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i < k+2) (d : Configuration n → ℝ)
    (l : Fin n) (C : ℝ≥0) (hd : ∀ σ, |d σ| ≤ C)
    (H : VectorDisorderBrownianSample n → ℝ) (A : ℝ≥0) (hA : ∀ ω, ‖H ω‖ ≤ A)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H) :
    let X := vectorFiniteJointState (n:=n) s β t ht.le (s.q i).toNNReal
    (∫ ω, H ω*nodeDerivative s β t d i (X ω) (EuclideanSpace.single l 1)
        ∂vectorFiniteDisorderTilt s β t a) =
      ∫ z, H z.1*d z.2*(∑ o : Option (Fin (k+1-i)), vectorTailStieltjesWeight s (k+1-i) o *
        nodeRawResidual s β t ht.le (i+stieltjesOffset o) z l)
        ∂vectorFiniteSpinPathLaw s β t a ht.le := by
  let X := vectorFiniteJointState (n:=n) s β t ht.le (s.q i).toNNReal
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let Q := vectorFiniteSpinPathLaw (n:=n) s β t a ht.le
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability s β t a ht.le
  let T := Option (Fin (k+1-i))
  let W := vectorTailStieltjesWeight s (k+1-i)
  let V := fun (o : T) (ω : VectorDisorderBrownianSample n) =>
    H ω * tailResidualExpectation s β t i (stieltjesOffset o) d l (X ω)
  let U := fun (o : T) (z : VectorDisorderBrownianSample n × Configuration n) =>
    H z.1*d z.2*nodeRawResidual s β t ht.le (i+stieltjesOffset o) z l
  have hOff (o : T) : i+stieltjesOffset o ≤ k+2 := by
    cases o with
    | none => simp only [stieltjesOffset,add_zero]; omega
    | some o =>
      have hh := o.isLt
      dsimp only [stieltjesOffset]
      omega
  have hX : Measurable X := measurable_vectorFiniteJointState s β t ht.le _
  have hmH : Measurable H := hH.mono ((vectorBrownianFiltration n).le _) le_rfl
  have hVi (o : T) : Integrable (V o) P := by
    have hm : Measurable (V o) := hmH.mul
      ((measurable_tailResidualExpectation s β t i (stieltjesOffset o) (hOff o) d l C hd).comp hX)
    refine Integrable.of_bound hm.aestronglyMeasurable ((A:ℝ)*(2*C)) (.of_forall fun ω => ?_)
    change ‖H ω*tailResidualExpectation s β t i (stieltjesOffset o) d l (X ω)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hA ω) (tailResidualExpectation_bound s β t i (stieltjesOffset o) d l C hd _)
      (norm_nonneg _) A.coe_nonneg
  have hUi (o : T) : Integrable (U o) Q := by
    let r := i+stieltjesOffset o
    let g := fun z : VectorDisorderBrownianSample n × Configuration n =>
      (vectorFiniteJointState s β t ht.le (s.q r).toNNReal z.1)
    have hg : Measurable g := (measurable_vectorFiniteJointState s β t ht.le _).comp measurable_fst
    have hm₁ : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => spinVector z.2 l) :=
      (measurable_of_finite fun σ : Configuration n => spinVector σ l).comp measurable_snd
    have hm₂ : Measurable (fun z => nodeRawMean s β t r (g z) l) :=
      (EuclideanSpace.proj l).continuous.measurable.comp ((measurable_nodeRawMean s β t r).comp hg)
    have hm : Measurable (U o) := ((hmH.comp measurable_fst).mul
      ((measurable_of_finite d).comp measurable_snd)).mul (hm₁.sub hm₂)
    refine Integrable.of_bound hm.aestronglyMeasurable ((A:ℝ)*C*2) (.of_forall fun z => ?_)
    change ‖H z.1*d z.2*(spinVector z.2 l-nodeRawMean s β t r (g z) l)‖ ≤ _
    rw [norm_mul,norm_mul]
    have h (σ : Configuration n) : ‖spinVector σ l‖ = 1 := Paper.abs_spinSign _
    have hx := (norm_sub_le (spinVector z.2 l) (nodeRawMean s β t r (g z) l)).trans
      (add_le_add (h z.2).le (nodeRawMean_component_bound s β t r (g z) l))
    exact mul_le_mul (mul_le_mul (hA z.1) (hd z.2) (norm_nonneg _) A.coe_nonneg)
      (hx.trans_eq (by norm_num)) (norm_nonneg _) (by positivity)
  change (∫ ω, H ω*nodeDerivative s β t d i (X ω) (EuclideanSpace.single l 1) ∂P) = _
  simp_rw [nodeDerivative_eq_tailResidualExpectation s β t d hd i hi,Finset.mul_sum]
  have eL (ω : VectorDisorderBrownianSample n) :
      (∑ o : T, H ω*(W o*tailResidualExpectation s β t i (stieltjesOffset o) d l (X ω))) =
        ∑ o : T, W o*V o ω := Finset.sum_congr rfl fun o _ => by dsimp only [V]; ring
  have eR (z : VectorDisorderBrownianSample n × Configuration n) :
      (∑ o : T, (H z.1*d z.2)*(W o*nodeRawResidual s β t ht.le (i+stieltjesOffset o) z l)) =
        ∑ o : T, W o*U o z := Finset.sum_congr rfl fun o _ => by dsimp only [U]; ring
  change (∫ ω, ∑ o : T, H ω*(W o*tailResidualExpectation s β t i (stieltjesOffset o) d l (X ω))
    ∂P) = ∫ z, ∑ o : T, (H z.1*d z.2)*(W o*nodeRawResidual s β t ht.le (i+stieltjesOffset o) z l) ∂Q
  simp_rw [eL,eR]
  rw [integral_finsetSum _ (fun o _ => (hVi o).const_mul (W o)),
    integral_finsetSum _ (fun o _ => (hUi o).const_mul (W o))]
  simp_rw [integral_const_mul]
  exact Finset.sum_congr rfl fun o _ => congrArg (fun p : ℝ => W o*p)
    (finiteMarked_residual_pairing s β t a hβ ht i (stieltjesOffset o) (hOff o) d l C hd H A hA hH)

end
end SKSharp.Energy
