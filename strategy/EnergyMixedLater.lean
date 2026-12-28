module
public import EnergyMixedLaterRead
public import EnergyReplacementPrice
public import EnergyExteriorPrediction

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

theorem branchLaw_fst_preserving (D : Trial) (p : Level) :
    MeasurePreserving Prod.fst (Path.branchLaw D p) (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  exact ⟨measurable_fst,Measure.fst_compProd (Path.law D) (Path.draw D p)⟩

def lateChildPayoff (D : Trial) (p : Level) (ν : Measure Level) (a : Level → ℝ) (l r : Level)
    (F : Path.Branch D → ℝ) : ℝ :=
  ∫ z, F z * centeredLeaf D p z * (Moving.later ν (fun q => Path.read D q (Path.X D q)) a l r z.1) ∂Path.branchLaw D p

def childThermalWeight (D : Trial) (p : Level) (F : Path.Branch D → ℝ) : ℝ :=
  ∫ z, |F z| * (centeredLeaf D p z)^2 ∂Path.branchLaw D p

theorem childPayoff_abs_le (D : Trial) (p : Level) {F : Path.Branch D → ℝ} (hF : Measurable F)
    {L : ℝ} (hL : ∀ z, ‖F z‖ ≤ L) {U : Path.Point D → ℝ} (hU : MemLp U ⊤ (Path.law D)) :
    |∫ z, F z*centeredLeaf D p z*U z.1 ∂Path.branchLaw D p| ≤
      Real.sqrt (childThermalWeight D p F) *
        Real.sqrt (∫ ω, Path.read D p (fun z => |F z|) ω * (U ω)^2 ∂Path.law D) := by
  let P := Path.law D
  let Q := Path.branchLaw D p
  let A := fun z : Path.Branch D => |F z| * (centeredLeaf D p z)^2
  let B := fun z : Path.Branch D => |F z| * (U z.1)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have : IsProbabilityMeasure Q := by unfold Q Path.branchLaw; infer_instance
  have hZ : MemLp (centeredLeaf D p) ⊤ Q := by
    refine MemLp.of_bound (centeredLeaf_measurable D p).aestronglyMeasurable 2 (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact centeredLeaf_bound D p z.1 z.1.2 z.2
  have hF' : MemLp F ⊤ Q := MemLp.of_bound hF.aestronglyMeasurable L (.of_forall hL)
  have hA : Integrable A Q := (Delay.bounded_mul hF'.abs (Power.boundedPow hZ 2)).integrable le_top
  have hU' : MemLp (fun z : Path.Branch D => U z.1) ⊤ Q := hU.comp_measurePreserving (branchLaw_fst_preserving D p)
  have hB : Integrable B Q := (Delay.bounded_mul hF'.abs (Power.boundedPow hU' 2)).integrable le_top
  have hEq : (∫ z, B z ∂Q) = ∫ ω, Path.read D p (fun z => |F z|) ω * (U ω)^2 ∂P := by
    rw [Measure.integral_compProd hB]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change (∫ σ, |F (ω,σ)| * U ω^2 ∂Path.draw D p ω) = (∫ σ, |F (ω,σ)| ∂Path.draw D p ω)*U ω^2
    exact integral_mul_const _ _
  have h := integral_abs_le_sqrt_mul (f:=fun z => F z*centeredLeaf D p z*U z.1) hA hB
    (.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (.of_forall fun z => ?_)
  swap
  · unfold A B
    rw [Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
      abs_mul,abs_mul]
    refine le_of_eq ?_
    calc
      _ = (Real.sqrt |F z|)^2 * |centeredLeaf D p z| * |U z.1| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = _ := by ring
  rw [hEq] at h
  exact abs_integral_le_integral_abs.trans h

theorem lateChildPayoff_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ν : Measure Level} [IsFiniteMeasure ν]
    (p l r : T → Level) (a : T → Level → ℝ) (ha : ∀ᵐ z ∂χ, Integrable (a z) ν)
    (F : T → Path.Branch D → ℝ) (hF : ∀ᵐ z ∂χ, Measurable (F z) ∧ ∃ L : ℝ, ∀ x, ‖F z x‖ ≤ L)
    {A B C : ℝ}
    (hA : Moving.Majorant χ (fun z => childThermalWeight D (p z) (F z)) A)
    (hY : Moving.NormCost (Path.law D) χ (fun z => Path.read D (p z) (fun x => |F z x|))
      (fun z => Moving.later ν (Path.Y D) (a z) (l z) (r z)) B)
    (hξ : Moving.NormCost (Path.law D) χ (fun z => Path.read D (p z) (fun x => |F z x|))
      (fun z => Moving.later ν (Path.xi D) (a z) (l z) (r z)) C) :
    Moving.Majorant χ (fun z => |lateChildPayoff D (p z) ν (a z) (l z) (r z) (F z)|)
      (Real.sqrt A*Real.sqrt (2*B+2*C)) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hD := hY.sub hξ
  refine (sqrtProduct_majorant hA hD.cost).mono ?_
  filter_upwards [ha,hF,hD.bounded] with z hz hFz hb
  let U := fun ω => Moving.later ν (Path.Y D) (a z) (l z) (r z) ω -
    Moving.later ν (Path.xi D) (a z) (l z) (r z) ω
  obtain ⟨hFm,L,hL⟩ := hFz
  have he := (branchLaw_fst_preserving D (p z)).quasiMeasurePreserving.ae
    (later_readX_eq D hN hρ hz (l z) (r z))
  have hh : lateChildPayoff D (p z) ν (a z) (l z) (r z) (F z) =
      ∫ x, F z x*centeredLeaf D (p z) x*U x.1 ∂Path.branchLaw D (p z) := by
    unfold lateChildPayoff
    refine integral_congr_ae (he.mono fun x hx => ?_)
    exact congrArg (fun t : ℝ => F z x * centeredLeaf D (p z) x * t) hx
  rw [hh]
  exact childPayoff_abs_le D (p z) hFm hL hb.2.2

end
end SKSharp.Energy
