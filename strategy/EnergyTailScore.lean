module
public import QuantitativePaper.VectorTailPosteriorJets

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def tailNodeResidual (s : RSBScheme k) (β t : ℝ) (N i : ℕ)
    (p : FiniteHistory (VectorState n) N × Configuration n) : Field n :=
  let x := p.1 (Fin.ofNat (N+1) i)
  spinVector p.2 - vectorMagnetization s β t x.1 (N-i) x.2

def stieltjesOffset {N : ℕ} : Option (Fin N) → ℕ
  | none => 0
  | some i => (i:ℕ)+1

private theorem tailPotential_differentiable (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (J i : ℕ) (z : Fin J → Field n) :
    Differentiable ℝ (fun x => vectorTailHistoryPotential s β t p x J i z) := by
  rw [vectorTailHistoryPotential_eq_translate]
  exact ((contDiff_vectorRecursion_field s β t p (J-i)).differentiable (by simp)).comp
    (differentiable_id.add (differentiable_const _))

private theorem tailPotential_fderiv (s : RSBScheme k) (β t : ℝ) (p : Couplings n × ℝ)
    (J i : ℕ) (z : Fin J → Field n) (x v : Field n) :
    fderiv ℝ (fun y => vectorTailHistoryPotential s β t p y J i z) x v =
      ⟪vectorMagnetization s β t p (J-i)
        (vectorHistoryFrom s β t (k+2-J) p x J z (Fin.ofNat (J+1) i)).2,v⟫_ℝ := by
  rw [vectorTailHistoryPotential_eq_translate,fderiv_comp_add_right,← inner_gradient_left,
    ← vectorMagnetization_eq_gradient]
  conv_rhs => rw [vectorHistoryFrom_field_eq_initial_add]

private theorem tailStieltjesPotential_fderiv (s : RSBScheme k) (β t : ℝ) (p : Couplings n × ℝ)
    (N : ℕ) (z : Fin (N+1) → Field n) (x v : Field n) (i : Option (Fin N)) :
    fderiv ℝ (vectorTailStieltjesPotential s β t p N z i) x v =
      ⟪vectorMagnetization s β t p (N+1-stieltjesOffset i)
        (vectorHistoryFrom s β t (k+2-(N+1)) p x (N+1) z
          (Fin.ofNat (N+2) (stieltjesOffset i))).2,v⟫_ℝ := by
  cases i <;> exact tailPotential_fderiv s β t p (N+1) _ z x v

theorem tailLogDensity_fderiv_eq_residual_sum (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (N : ℕ) (hN : N+1 ≤ k+2)
    (z : (Fin (N+1) → Field n) × Configuration n) (x v : Field n) :
    fderiv ℝ (fun y => vectorTailPosteriorLogDensity s β t p y (N+1) z) x v =
      ∑ i : Option (Fin N), vectorTailStieltjesWeight s N i *
        ⟪tailNodeResidual s β t (N+1) (stieltjesOffset i)
          (vectorTailCoordinateJointMap s β t p x (N+1) z),v⟫_ℝ := by
  let J := N+1
  let w := (vectorHistoryFrom s β t (k+2-J) p 0 J z.1 (Fin.last J)).2
  let U := vectorTailStieltjesPotential s β t p N z.1
  let M := fun i : Option (Fin N) =>
    vectorMagnetization s β t p (J-stieltjesOffset i)
      (vectorHistoryFrom s β t (k+2-J) p x J z.1 (Fin.ofNat (J+1) (stieltjesOffset i))).2
  let a := vectorTailStieltjesWeight s N
  have hU (i : Option (Fin N)) : Differentiable ℝ (U i) := by
    cases i <;> exact tailPotential_differentiable s β t p J _ z.1
  have hT : Differentiable ℝ (fun y => vectorTerminalExponent n β t p (y+w) z.2) := by
    rw [vectorTerminalExponent_eq_affine]
    exact (differentiable_const _).add (innerSL ℝ (spinVector z.2)).differentiable
  have hA (i : Option (Fin N)) : Differentiable ℝ (fun y => a i * U i y) :=
    (hU i).const_mul _
  have hSum : Differentiable ℝ (fun y => ∑ i : Option (Fin N), a i * U i y) :=
    Differentiable.fun_sum (fun i _ => hA i)
  rw [vectorTailLogDensity_stieltjes_sum s β t p N hN]
  change fderiv ℝ ((fun y => vectorTerminalExponent n β t p (y+w) z.2) -
     (fun y => ∑ i, a i*U i y)) x v = _
  rw [fderiv_sub (hT x) (hSum x),vectorTerminalExponent_eq_affine,fderiv_const_add,
    ContinuousLinearMap.fderiv,fderiv_fun_sum (fun i _ => hA i x)]
  simp only [sub_apply, innerSL_apply_apply, sum_apply]
  have he (i : Option (Fin N)) : fderiv ℝ (fun y => a i*U i y) x v = a i*⟪M i,v⟫_ℝ := by
    rw [fderiv_const_mul (hU i x),smul_apply,smul_eq_mul]
    rw [tailStieltjesPotential_fderiv s β t p N z.1 x v i]
  simp only [he]
  have hM (i : Option (Fin N)) :
      tailNodeResidual s β t J (stieltjesOffset i) (vectorTailCoordinateJointMap s β t p x J z) =
        spinVector z.2 - M i := by
    unfold tailNodeResidual vectorTailCoordinateJointMap M
    have hp (g : ℕ) : (vectorHistoryFrom s β t (k+2-J) p x J z.1 (Fin.ofNat (J+1) g)).1 = p :=
      vectorHistoryFrom_disorder s β t (k+2-J) p x J z.1 _
    simp only [hp]
  change ⟪spinVector z.2,v⟫_ℝ - ∑ i, a i * ⟪M i,v⟫_ℝ =
    ∑ i, a i * ⟪tailNodeResidual s β t J (stieltjesOffset i)
      (vectorTailCoordinateJointMap s β t p x J z),v⟫_ℝ
  simp only [hM,inner_sub_left,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have hw : ∑ i : Option (Fin N), a i = 1 := vectorTailStieltjesWeight_sum s N hN
  rw [hw,one_mul]

end
end SKSharp.Energy
