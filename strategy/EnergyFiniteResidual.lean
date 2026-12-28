module
public import EnergyTailTransport
public import EnergyFiniteNode

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def nodeRawMean (s : RSBScheme k) (β t : ℝ) (i : ℕ) (x : VectorState n) : Field n :=
  vectorMagnetization s β t x.1 (k+2-i) x.2

def nodeRawResidual (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (z : VectorDisorderBrownianSample n × Configuration n) : Field n :=
  spinVector z.2 - nodeRawMean s β t i
    (vectorFiniteJointState s β t ht (s.q i).toNNReal z.1)

theorem measurable_nodeRawMean (s : RSBScheme k) (β t : ℝ) (i : ℕ) :
    Measurable (nodeRawMean (n:=n) s β t i) :=
  (contDiff_vectorMagnetization_joint s β t (k+2-i)).continuous.measurable

theorem nodeRawMean_component_bound (s : RSBScheme k) (β t : ℝ) (i : ℕ) (x : VectorState n) (l : Fin n) :
    ‖nodeRawMean s β t i x l‖ ≤ 1 :=
  vectorMagnetization_component_bound s β t x.1 (k+2-i) x.2 l

private theorem norm_spinVector_component (σ : Configuration n) (l : Fin n) :
    ‖spinVector σ l‖ = 1 := by
  change |Paper.spinSign (σ l)| = _
  exact Paper.abs_spinSign _

def tailResidualExpectation (s : RSBScheme k) (β t : ℝ) (i off : ℕ)
    (d : Configuration n → ℝ) (l : Fin n) (x : VectorState n) : ℝ :=
  ∫ z, d z.2*((tailNodeResidual s β t (k+2-i) off z) l)
    ∂vectorTailPosteriorLaw s β t x.1 x.2 (k+2-i)

private theorem tailResidual_coordinate (s : RSBScheme k) (β t : ℝ) (i off : ℕ)
    (z : FiniteHistory (VectorState n) (k+2-i) × Configuration n)
    (l : Fin n) :
    tailNodeResidual s β t (k+2-i) off z l =
      spinVector z.2 l-nodeRawMean s β t (i+off) (historyObservation (k+2-i) off z.1) l := by
  dsimp only [tailNodeResidual,nodeRawMean,historyObservation]
  rw [PiLp.sub_apply,Nat.sub_sub]

private theorem tailResidualExpectation_eq_future (s : RSBScheme k) (β t : ℝ) (i off : ℕ)
    (hi : i+off ≤ k+2) (d : Configuration n → ℝ) (l : Fin n) (C : ℝ)
    (hd : ∀ σ, |d σ| ≤ C) (x : VectorState n) :
    tailResidualExpectation s β t i off d l x =
      vectorFiniteFutureExpectation s β t i (i+off)
        (vectorBackwardMean s β t (fun σ => d σ*spinVector σ l) (i+off)) x -
      vectorFiniteFutureExpectation s β t i (i+off)
        (fun y => nodeRawMean s β t (i+off) y l * vectorBackwardMean s β t d (i+off) y) x := by
  let J := k+2-i
  let i' := i+off
  let P := vectorTailPosteriorLaw s β t x.1 x.2 J
  let F := fun y => nodeRawMean s β t i' y l
  let d' := fun σ => d σ * spinVector σ l
  have hF : Measurable F := (EuclideanSpace.proj l).continuous.measurable.comp
    (measurable_nodeRawMean s β t i')
  have hd' (σ : Configuration n) : ‖d' σ‖ ≤ C := by
    rw [show d' σ = d σ*spinVector σ l by rfl,norm_mul,norm_spinVector_component,mul_one]
    exact hd σ
  have hF' (y : VectorState n) : |F y| ≤ 1 := nodeRawMean_component_bound s β t i' y l
  have h1 : Integrable (fun z : FiniteHistory (VectorState n) J × Configuration n => d' z.2) P :=
    Integrable.of_bound ((measurable_of_finite d').comp measurable_snd).aestronglyMeasurable C
      (.of_forall fun z => hd' z.2)
  have h2 : Integrable (fun z : FiniteHistory (VectorState n) J × Configuration n =>
      F (historyObservation J off z.1)*d z.2) P := by
    have hm : Measurable (fun z : FiniteHistory (VectorState n) J × Configuration n =>
        F (historyObservation J off z.1)*d z.2) :=
      (hF.comp ((measurable_historyObservation J off).comp measurable_fst)).mul
        ((measurable_of_finite d).comp measurable_snd)
    apply Integrable.of_bound hm.aestronglyMeasurable C
    exact .of_forall fun z => by
      change ‖F (historyObservation J off z.1)*d z.2‖ ≤ C
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul (hF' _) (hd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hi' : i ≤ i' := Nat.le_add_right _ _
  have ho : i'-i=off := Nat.add_sub_cancel_left _ _
  have e1 := integral_tailPosterior_node_spin s β t i i' hi' hi x (fun _ => 1)
    measurable_const 1 (by simp) d' C hd'
  simp only [one_mul] at e1
  have e2 := integral_tailPosterior_node_spin s β t i i' hi' hi x F hF 1 hF' d C hd
  rw [ho] at e2
  unfold tailResidualExpectation
  simp_rw [tailResidual_coordinate s β t i off, mul_sub,
    mul_comm (d _) (nodeRawMean _ _ _ _ _ _)]
  change (∫ z, d' z.2-F (historyObservation J off z.1)*d z.2 ∂P) = _
  rw [integral_sub h1 h2,e1,e2]

theorem measurable_tailResidualExpectation (s : RSBScheme k) (β t : ℝ) (i off : ℕ)
    (hi : i+off ≤ k+2) (d : Configuration n → ℝ) (l : Fin n) (C : ℝ)
    (hd : ∀ σ, |d σ| ≤ C) :
    Measurable (tailResidualExpectation s β t i off d l) := by
  rw [funext (tailResidualExpectation_eq_future s β t i off hi d l C hd)]
  unfold vectorFiniteFutureExpectation
  have hG (w : Configuration n → ℝ) :
      Measurable (vectorBackwardMean s β t w (i+off)) := measurable_vectorBackwardMean s β t w _
  exact (OverlapPaper.sourceKernelExpectation_measurable _ _ (hG _) _).sub
    (OverlapPaper.sourceKernelExpectation_measurable _ _
      (((EuclideanSpace.proj l).continuous.measurable.comp (measurable_nodeRawMean s β t _)).mul (hG _)) _)

theorem tailResidualExpectation_bound (s : RSBScheme k) (β t : ℝ) (i off : ℕ)
    (d : Configuration n → ℝ) (l : Fin n) (C : ℝ)
    (hd : ∀ σ, |d σ| ≤ C) (x : VectorState n) :
    ‖tailResidualExpectation s β t i off d l x‖ ≤ 2*C := by
  unfold tailResidualExpectation
  have h := norm_integral_le_of_norm_le_const (C := 2*C)
    (μ := vectorTailPosteriorLaw s β t x.1 x.2 (k+2-i))
    (f := fun z => d z.2 * tailNodeResidual s β t (k+2-i) off z l)
    (.of_forall fun z => by
      rw [norm_mul,Real.norm_eq_abs (d z.2),tailResidual_coordinate s β t i off]
      have h' := (norm_sub_le (spinVector z.2 l) (nodeRawMean s β t (i+off)
        (historyObservation (k+2-i) off z.1) l)).trans (add_le_add
          (norm_spinVector_component z.2 l).le (nodeRawMean_component_bound s β t _ _ l))
      rw [show (1:ℝ)+1=2 by norm_num] at h'
      exact (mul_le_mul (hd z.2) h' (norm_nonneg _)
        ((abs_nonneg _).trans (hd z.2))).trans_eq (mul_comm _ _))
  simpa only [probReal_univ,mul_one] using h

private theorem integrable_weightedFuture (s : RSBScheme k) (β t a : ℝ)
    (ht : t ≤ 1) (i u : ℕ) (H : VectorDisorderBrownianSample n → ℝ)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H)
    {A : ℝ} (hA : ∀ ω, ‖H ω‖ ≤ A) (F : VectorState n → ℝ) (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ y, |F y| ≤ B) :
    Integrable (fun ω => H ω*vectorFiniteFutureExpectation s β t i u F
      (vectorFiniteJointState s β t ht (s.q i).toNNReal ω)) (vectorFiniteDisorderTilt s β t a) := by
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let G := vectorFiniteFutureExpectation s β t i u F
  have hG : Measurable G := OverlapPaper.sourceKernelExpectation_measurable _ _ hF _
  have hGb (y : VectorState n) : ‖G y‖ ≤ B :=
    OverlapPaper.sourceKernelExpectation_abs_le _ (fun _ => inferInstance) _ hF B hB hFb _ y
  have hX := measurable_vectorFiniteJointState (n:=n) s β t ht (s.q i).toNNReal
  have hm : Measurable (fun ω => H ω*G (vectorFiniteJointState s β t ht (s.q i).toNNReal ω)) :=
    (hH.mono ((vectorBrownianFiltration n).le _) le_rfl).mul (hG.comp hX)
  exact Integrable.of_bound hm.aestronglyMeasurable (A*B) (.of_forall fun ω => by
    change ‖H ω * G _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hA ω) (hGb _) (norm_nonneg _) ((norm_nonneg _).trans (hA ω)))

theorem finiteMarked_residual_pairing (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (i off : ℕ) (hi : i+off ≤ k+2)
    (d : Configuration n → ℝ) (l : Fin n) (C : ℝ≥0) (hd : ∀ σ, |d σ| ≤ C)
    (H : VectorDisorderBrownianSample n → ℝ) (A : ℝ≥0) (hA : ∀ ω, ‖H ω‖ ≤ A)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H) :
    (∫ ω, H ω*tailResidualExpectation s β t i off d l
        (vectorFiniteJointState s β t ht.le (s.q i).toNNReal ω) ∂vectorFiniteDisorderTilt s β t a) =
      ∫ z, H z.1*d z.2*nodeRawResidual s β t ht.le (i+off) z l
        ∂vectorFiniteSpinPathLaw s β t a ht.le := by
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let Q := vectorFiniteSpinPathLaw (n:=n) s β t a ht.le
  let : IsProbabilityMeasure Q := vectorFiniteSpinPathLaw_probability s β t a ht.le
  let i' := i+off
  let X := fun j (ω : VectorDisorderBrownianSample n) =>
    vectorFiniteJointState s β t ht.le (s.q j).toNNReal ω
  let F := fun y => nodeRawMean s β t i' y l
  let d' := fun σ => d σ * spinVector σ l
  have hF : Measurable F := (EuclideanSpace.proj l).continuous.measurable.comp
    (measurable_nodeRawMean s β t i')
  have hF' (y : VectorState n) : ‖F y‖ ≤ 1 := nodeRawMean_component_bound s β t i' y l
  have hd' (σ : Configuration n) : ‖d' σ‖ ≤ C := by
    change ‖d σ * spinVector σ l‖ ≤ _
    rw [norm_mul,norm_spinVector_component,mul_one]
    exact hd σ
  have hI : i ≤ i' := Nat.le_add_right _ _
  have hG₁ : ∀ y : VectorState n, |vectorBackwardMean s β t d' i' y| ≤ C :=
    abs_vectorBackwardMean_le s β t d' C hd' i'
  have hG₂ (y : VectorState n) : |F y*vectorBackwardMean s β t d i' y| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul (hF' y)
      (abs_vectorBackwardMean_le s β t d C hd i' y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let G₁ := vectorFiniteFutureExpectation s β t i i' (vectorBackwardMean s β t d' i')
  let G₂ := vectorFiniteFutureExpectation s β t i i' (fun y => F y*vectorBackwardMean s β t d i' y)
  have hJ₁ : Integrable (fun ω => H ω*G₁ (X i ω)) P :=
    integrable_weightedFuture s β t a ht.le i i' H hH hA _
      (measurable_vectorBackwardMean s β t d' i') C.coe_nonneg hG₁
  have hJ₂ : Integrable (fun ω => H ω*G₂ (X i ω)) P :=
    integrable_weightedFuture s β t a ht.le i i' H hH hA _
      (hF.mul (measurable_vectorBackwardMean s β t d i')) C.coe_nonneg hG₂
  have hX := measurable_vectorFiniteJointState (n:=n) s β t ht.le (s.q i').toNNReal
  have hHm : Measurable H := hH.mono ((vectorBrownianFiltration n).le _) le_rfl
  have g₁ : Integrable (fun z : VectorDisorderBrownianSample n × Configuration n =>
      H z.1*d' z.2) Q :=
    Integrable.of_bound (((hHm.comp measurable_fst).mul
      ((measurable_of_finite d').comp measurable_snd)).aestronglyMeasurable) (A*C:ℝ)
      (.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul (hA z.1) (hd' z.2) (norm_nonneg _) A.coe_nonneg)
  have g₂ : Integrable (fun z : VectorDisorderBrownianSample n × Configuration n =>
      H z.1*F (X i' z.1)*d z.2) Q := by
    have hm := ((hHm.mul (hF.comp hX)).comp measurable_fst).mul
      ((measurable_of_finite d).comp measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable (A*C:ℝ) (.of_forall fun z => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_mul (hA z.1) (hF' _) (norm_nonneg _) A.coe_nonneg).trans_eq (mul_one _))
      (hd z.2) (norm_nonneg _) A.coe_nonneg
  have hq₁ := finiteMarked_future_pairing s β t a hβ ht i i' hI hi (fun _ => 1) measurable_const 1
    (by simp) d' C hd' H A hA hH
  have hq₂ := finiteMarked_future_pairing s β t a hβ ht i i' hI hi F hF 1 hF' d C hd H A hA hH
  have he₁ (x : VectorState n) : (∫ z, (1:ℝ)*d' z.2
      ∂vectorTailPosteriorLaw s β t x.1 x.2 (k+2-i)) = G₁ x := by
    simpa only [one_mul] using integral_tailPosterior_node_spin s β t i i' hI hi x (fun _ => 1)
      measurable_const 1 (by simp) d' C hd'
  have he₂ (x : VectorState n) : (∫ z, F (historyObservation (k+2-i) (i'-i) z.1)*d z.2
      ∂vectorTailPosteriorLaw s β t x.1 x.2 (k+2-i)) = G₂ x :=
    integral_tailPosterior_node_spin s β t i i' hI hi x F hF 1 hF' d C hd
  dsimp only at hq₁ hq₂
  simp_rw [he₁,mul_one] at hq₁
  simp_rw [he₂] at hq₂
  simp_rw [tailResidualExpectation_eq_future s β t i off hi d l C hd]
  change (∫ ω,H ω*(G₁ (X i ω)-G₂ (X i ω)) ∂P) = _
  simp_rw [mul_sub]
  rw [integral_sub hJ₁ hJ₂,← hq₁,← hq₂,← integral_sub g₁ g₂]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change H z.1*d' z.2-H z.1*F (X i' z.1)*d z.2 =
      H z.1*d z.2*(spinVector z.2 l-F (X i' z.1))
    unfold d'
    ring

end
end SKSharp.Energy
