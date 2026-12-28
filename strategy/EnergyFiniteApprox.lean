module
public import EnergyFiniteNode
public import EnergyBrownian
public import EnergyBrownianSize
public import EnergyStepEstimates
public import QuantitativePaper.VectorDyadicGridLawAgreement

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def nodeInnovationCoefficient (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (i : ℕ) (r : ℝ≥0) (j : Fin n)
    (ω : VectorDisorderBrownianSample n) : ℝ :=
  Real.sqrt ((1-t)*β^2) *
    nodeDerivative s β t d i (vectorFiniteJointState s β t ht r ω) (EuclideanSpace.single j 1)

def nodeInnovation (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (i : ℕ) (r u : ℝ≥0) (ω : VectorDisorderBrownianSample n) : ℝ :=
  incrementLinear r u (nodeInnovationCoefficient s β t ht d i r) ω

def nodeDerivativeBound (n : ℕ) : ℝ := 2*Real.sqrt (n:ℝ)

def nodeDerivativeLip (n : ℕ) : ℝ := 2*(nodeDerivativeBound n)^2

def nodeInnovationAmplitude (n : ℕ) (β t : ℝ) : ℝ :=
  Real.sqrt ((1-t)*β^2)*nodeDerivativeBound n

theorem nodeInnovationAmplitude_nonneg (n : ℕ) (β t : ℝ) :
    0 ≤ nodeInnovationAmplitude n β t := by
  unfold nodeInnovationAmplitude nodeDerivativeBound
  positivity

theorem nodeInnovationCoefficient_past (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (r : ℝ≥0) (j : Fin n) :
    Measurable[vectorBrownianFiltration n r] (nodeInnovationCoefficient s β t ht d i r j) :=
  measurable_const.mul (adapted_nodeDerivative_apply s β t ht d hd i r _)

theorem nodeDerivative_bound (s : RSBScheme k) (β t : ℝ) (d : Configuration n → ℝ)
    (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (x : VectorState n) :
    ‖nodeDerivative s β t d i x‖ ≤ nodeDerivativeBound n := by
  simpa only [nodeDerivative,nodeDerivativeBound,one_mul] using
    (nodeObservable_spatial_jets s β t d 1 hd i x.1).2.1 x.2

theorem nodeInnovationCoefficient_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1)
    (i : ℕ) (r : ℝ≥0) (j : Fin n) (ω : VectorDisorderBrownianSample n) :
    ‖nodeInnovationCoefficient s β t ht d i r j ω‖ ≤ nodeInnovationAmplitude n β t := by
  unfold nodeInnovationCoefficient nodeInnovationAmplitude
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine ((nodeDerivative s β t d i (vectorFiniteJointState s β t ht r ω)).le_opNorm _).trans ?_
  have he : ‖(EuclideanSpace.single j (1:ℝ) : Field n)‖ = 1 := by simp
  rw [he,mul_one]
  exact nodeDerivative_bound s β t d hd i _

private theorem field_coordinate_expansion (v : Field n) :
    (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v := by
  apply PiLp.ext
  intro l
  change (EuclideanSpace.proj l) (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v l
  rw [map_sum]
  simp

theorem nodeInnovation_eq_fderiv (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (i : ℕ) (r u : ℝ≥0) (ω : VectorDisorderBrownianSample n) :
    nodeInnovation s β t ht d i r u ω = nodeDerivative s β t d i (vectorFiniteJointState s β t ht r ω)
      (Real.sqrt ((1-t)*β^2) • disorderVectorBrownianIncrement r u ω) := by
  let v := disorderVectorBrownianIncrement r u ω
  let D := nodeDerivative s β t d i (vectorFiniteJointState s β t ht r ω)
  have he : D v = ∑ j : Fin n, v j * D (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← field_coordinate_expansion v]
    simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ j : Fin n, Real.sqrt ((1-t)*β^2) * D (EuclideanSpace.single j 1) * v j) = _
  rw [map_smul,smul_eq_mul,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem measurable_nodeInnovation (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1) (i : ℕ) (r u : ℝ≥0) :
    Measurable (nodeInnovation s β t ht d i r u) := by
  unfold nodeInnovation incrementLinear
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((nodeInnovationCoefficient_past s β t ht d hd i r j).mono
    ((vectorBrownianFiltration n).le r) le_rfl).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp (measurable_disorderVectorBrownianIncrement r u))

theorem conditional_nodeInnovation (s : RSBScheme k) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1)
    (i : ℕ) (r u : ℝ≥0) (hru : r ≤ u) :
    (vectorMeasureDisorderTilt μ β t a)[nodeInnovation s β t ht d i r u | vectorBrownianFiltration n r]
      =ᵐ[vectorMeasureDisorderTilt μ β t a] 0 := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a ht
  exact conditional_incrementLinear μ β t a ht r u hru _
    (nodeInnovationCoefficient_past s β t ht d hd i r) (fun j =>
      Integrable.of_bound (((nodeInnovationCoefficient_past s β t ht d hd i r j).mono
        ((vectorBrownianFiltration n).le r) le_rfl).aestronglyMeasurable) _
        (.of_forall (nodeInnovationCoefficient_bound s β t ht d hd i r j)))

theorem nodeInnovation_L2 (s : RSBScheme k) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1)
    (i : ℕ) (r u : ℝ≥0) (hru : r ≤ u) :
    let P := vectorMeasureDisorderTilt μ β t a
    let I := nodeInnovation s β t ht d i r u
    let C := nodeInnovationAmplitude n β t
    MemLp I 2 P ∧ MemLp (fun ω => I ω^2) 2 P ∧
      lpNorm I 2 P ≤ C*Real.sqrt (vectorGaussianNormMoment n 2)*Real.sqrt ((u:ℝ)-r) ∧
      lpNorm (fun ω => I ω^2) 2 P ≤ C^2*Real.sqrt (vectorGaussianNormMoment n 4)*((u:ℝ)-r) := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let I := nodeInnovation s β t ht d i r u
  let v := disorderVectorBrownianIncrement (n:=n) r u
  let C := nodeInnovationAmplitude n β t
  have hC : 0 ≤ C := nodeInnovationAmplitude_nonneg n β t
  have hB (ω : VectorDisorderBrownianSample n) : ‖I ω‖ ≤ C*‖v ω‖ := by
    change ‖nodeInnovation s β t ht d i r u ω‖ ≤ _
    rw [nodeInnovation_eq_fderiv]
    let D := nodeDerivative s β t d i (vectorFiniteJointState s β t ht r ω)
    change ‖D (Real.sqrt ((1-t)*β^2) • v ω)‖ ≤ _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (nodeDerivative_bound s β t d hd i _) (norm_nonneg _)))
      (Real.sqrt_nonneg _)).trans_eq (by unfold C nodeInnovationAmplitude; ring)
  have hB2 (ω : VectorDisorderBrownianSample n) : ‖I ω^2‖ ≤ C^2*‖v ω‖^2 := by
    rw [norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
  have hI : Measurable I := measurable_nodeInnovation s β t ht d hd i r u
  obtain ⟨h1,he1⟩ := increment_norm_L2 (n := n) μ β t a ht r u hru
  obtain ⟨h2,he2⟩ := increment_normSq_L2 (n := n) μ β t a ht r u hru
  have h1C : MemLp ((C:ℝ) • (fun ω => ‖v ω‖)) 2 P := h1.const_mul _
  have h2C : MemLp ((C^2:ℝ) • (fun ω => ‖v ω‖^2)) 2 P := h2.const_mul _
  refine ⟨h1C.mono' hI.aestronglyMeasurable (.of_forall hB),
    h2C.mono' (hI.pow_const 2).aestronglyMeasurable (.of_forall hB2),?_,?_⟩
  · have hh := lpNorm_mono_real (f := I) h1C hB
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC] at hh
    have he : lpNorm (fun ω => ‖v ω‖) 2 P = Real.sqrt ((u:ℝ)-r) *
        Real.sqrt (vectorGaussianNormMoment n 2) := he1
    rw [he] at hh
    exact hh.trans_eq (by ring)
  · have hh := lpNorm_mono_real (f := fun ω => I ω^2) h2C hB2
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (sq_nonneg C)] at hh
    have he : lpNorm (fun ω => ‖v ω‖^2) 2 P = ((u:ℝ)-r) *
        Real.sqrt (vectorGaussianNormMoment n 4) := he2
    rw [he] at hh
    exact hh.trans_eq (by ring)

end
end SKSharp.Energy
