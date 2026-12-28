module
public import EnergyDetachedArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]

abbrev SpinPair (D : Trial) := Configuration D.N × Configuration D.N

def activeCovariance (D : Trial) (Q : Measure (SpinPair D)) (x : Field D.N) : RealMatrix D.N :=
  Matrix.of fun i j =>
    ∫ z, (Path.unitSpin D z.1-x) i*(Path.unitSpin D z.2-x) j ∂Q

theorem activePair_response (D : Trial) (Q : Measure (SpinPair D)) [IsProbabilityMeasure Q]
    (x e : Field D.N) (g : ℝ) (hQ : (∫ z, Path.unitSpin D z.1 ∂Q) = x) :
    (∫ z, ⟪x,Path.unitSpin D z.1-x⟫_ℝ * (⟪Path.unitSpin D z.2,e⟫_ℝ-g) ∂Q) =
      ⟪x,matrixOp (activeCovariance D Q x) e⟫_ℝ := by
  let a := fun z : SpinPair D => Path.unitSpin D z.1-x
  let b := fun z : SpinPair D => Path.unitSpin D z.2-x
  have ha : (∫ z, ⟪x,a z⟫_ℝ ∂Q) = 0 := by
    have h := (innerSL ℝ x).integral_comp_comm (μ := Q) (φ := a) Integrable.of_finite
    change (∫ z, ⟪x,a z⟫_ℝ ∂Q) = ⟪x,∫ z, a z ∂Q⟫_ℝ at h
    rw [h]
    unfold a
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hQ, integral_const, probReal_univ,
      one_smul, sub_self, inner_zero_right]
  have he (z : SpinPair D) :
      ⟪x,a z⟫_ℝ * (⟪Path.unitSpin D z.2,e⟫_ℝ-g) =
        ⟪x,a z⟫_ℝ * ⟪b z,e⟫_ℝ+⟪x,a z⟫_ℝ * (⟪x,e⟫_ℝ-g) := by
    simp only [b, inner_sub_left]
    ring
  change (∫ z, ⟪x,a z⟫_ℝ * (⟪Path.unitSpin D z.2,e⟫_ℝ-g) ∂Q) = _
  rw [show (∫ z, ⟪x,a z⟫_ℝ * (⟪Path.unitSpin D z.2,e⟫_ℝ-g) ∂Q) =
    ∫ z, ⟪x,a z⟫_ℝ * ⟪b z,e⟫_ℝ+⟪x,a z⟫_ℝ * (⟪x,e⟫_ℝ-g) ∂Q from
      integral_congr_ae (.of_forall he),
    integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const, ha, zero_mul, add_zero]
  have hprod (z : SpinPair D) : ⟪x,a z⟫_ℝ * ⟪b z,e⟫_ℝ =
      ∑ i : Fin D.N, ∑ j : Fin D.N, x i*e j*(a z i*b z j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [show (∫ z, ⟪x,a z⟫_ℝ * ⟪b z,e⟫_ℝ ∂Q) =
    ∫ z, ∑ i : Fin D.N, ∑ j : Fin D.N, x i*e j*(a z i*b z j) ∂Q from
      integral_congr_ae (.of_forall hprod), integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [matrixOp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  change x i*e j*(activeCovariance D Q x i j) = _
  ring

theorem activeExterior_response (D : Trial) (Q : Measure (SpinPair D)) [IsProbabilityMeasure Q]
    (P : Measure (Configuration D.N)) [IsProbabilityMeasure P] (x e : Field D.N) (g : ℝ)
    (hQ : (∫ z, Path.unitSpin D z.1 ∂Q) = x)
    (hP : (∫ σ, Path.unitSpin D σ ∂P) = x) :
    (∫ z : SpinPair D × SpinPair D,
      (QuantitativePaper.overlap D.N z.1.1 z.2.2 - QuantitativePaper.overlap D.N z.2.1 z.2.2) *
        (⟪Path.unitSpin D z.1.2,e⟫_ℝ-g) ∂Q.prod (P.prod P)) =
      ⟪x,matrixOp (activeCovariance D Q x) e⟫_ℝ := by
  let H := fun z : SpinPair D × SpinPair D =>
    ⟪Path.unitSpin D z.2.2, Path.unitSpin D z.1.1-Path.unitSpin D z.2.1⟫_ℝ *
      (⟪Path.unitSpin D z.1.2,e⟫_ℝ-g)
  have he (z : SpinPair D × SpinPair D) :
      (QuantitativePaper.overlap D.N z.1.1 z.2.2 - QuantitativePaper.overlap D.N z.2.1 z.2.2) *
        (⟪Path.unitSpin D z.1.2,e⟫_ℝ-g) = H z := by
    simp only [H, ← Path.spin_overlap D, inner_sub_right]
    rw [real_inner_comm (Path.unitSpin D z.2.2) (Path.unitSpin D z.1.1),
      real_inner_comm (Path.unitSpin D z.2.2) (Path.unitSpin D z.2.1)]
  rw [integral_congr_ae (.of_forall he), integral_prod H Integrable.of_finite]
  rw [← activePair_response D Q x e g hQ]
  apply integral_congr_ae (.of_forall fun a => ?_)
  rw [integral_prod (fun z => H (a,z)) Integrable.of_finite]
  let c := ⟪Path.unitSpin D a.2,e⟫_ℝ-g
  have hC (d : Configuration D.N) :
      (∫ σ, H (a,(d,σ)) ∂P) = ⟪x,Path.unitSpin D a.1-Path.unitSpin D d⟫_ℝ * c := by
    change (∫ σ, ⟪Path.unitSpin D σ, Path.unitSpin D a.1-Path.unitSpin D d⟫_ℝ * c ∂P) = _
    rw [integral_mul_const]
    congr 1
    let v := Path.unitSpin D a.1-Path.unitSpin D d
    have h := (innerSL ℝ v).integral_comp_comm (μ := P) (φ := Path.unitSpin D) Integrable.of_finite
    change (∫ σ, ⟪v,Path.unitSpin D σ⟫_ℝ ∂P) = ⟪v,∫ σ, Path.unitSpin D σ ∂P⟫_ℝ at h
    rw [hP] at h
    calc
      (∫ σ, ⟪Path.unitSpin D σ,v⟫_ℝ ∂P) = ∫ σ, ⟪v,Path.unitSpin D σ⟫_ℝ ∂P :=
        integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
      _ = ⟪v,x⟫_ℝ := h
      _ = ⟪x,v⟫_ℝ := real_inner_comm _ _
  simp_rw [hC, integral_mul_const, inner_sub_right]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul]
  have h := (innerSL ℝ x).integral_comp_comm (μ := P) (φ := Path.unitSpin D) Integrable.of_finite
  change (∫ d, ⟪x,Path.unitSpin D d⟫_ℝ ∂P) = ⟪x,∫ d, Path.unitSpin D d ∂P⟫_ℝ at h
  rw [h,hP]

theorem detached_centered_response (D : Trial) (hρ : 0 < D.ρ) (t p : Level)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω)
    (Q : Kernel (Sample D) (SpinPair D)) [IsMarkovKernel Q]
    (hQ : ∀ᵐ ω ∂Path.law D, (∫ y, Path.unitSpin D y.1 ∂Q ω) = Path.x D p ω)
    (g : ℝ) :
    ∀ᵐ ω ∂Path.law D,
      (∫ v, (H v-(∫ u, H u ∂K ω)) *
        (∫ z : SpinPair D × SpinPair D,
          (QuantitativePaper.overlap D.N z.1.1 z.2.2-QuantitativePaper.overlap D.N z.2.1 z.2.2) *
            (QuantitativePaper.overlap D.N z.1.2 (e v)-g)
            ∂(Q ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))) ∂K ω) =
      ⟪Path.x D p ω,matrixOp (activeCovariance D (Q ω) (Path.x D p ω))
        (detachedExterior D t K e H ω)⟫_ℝ := by
  filter_upwards [hQ, drawUnitSpin_eq_x D hρ p, detachedExterior_centered D hρ t K e H hK] with ω hω hx he
  let x := Path.x D p ω
  let A := activeCovariance D (Q ω) x
  let W := fun v => H v-(∫ u, H u ∂K ω)
  have hC (v : Λ) :
      (∫ z : SpinPair D × SpinPair D,
          (QuantitativePaper.overlap D.N z.1.1 z.2.2-QuantitativePaper.overlap D.N z.2.1 z.2.2) *
            (QuantitativePaper.overlap D.N z.1.2 (e v)-g)
            ∂(Q ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))) =
        ⟪x,matrixOp A (Path.unitSpin D (e v))⟫_ℝ := by
    simpa only [Path.spin_overlap D] using
      activeExterior_response D (Q ω) (Path.draw D p ω) x (Path.unitSpin D (e v)) g hω hx
  simp_rw [hC]
  let L := (innerSL ℝ x).comp (matrixOp A)
  have h := L.integral_comp_comm (μ := K ω)
    (φ := fun v => W v • Path.unitSpin D (e v)) Integrable.of_finite
  have hL (v) : L (W v • Path.unitSpin D (e v)) =
      W v*⟪x,matrixOp A (Path.unitSpin D (e v))⟫_ℝ := by
    rw [map_smul]
    rfl
  simp_rw [hL] at h
  rw [show (∫ v, W v • Path.unitSpin D (e v) ∂K ω) = detachedExterior D t K e H ω from he] at h
  exact h

end
end SKSharp.Energy
