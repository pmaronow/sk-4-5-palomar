module
public import MovingPhysical
public import ShortThermalMatrixOrder
public import EnergyCross
public import EnergyFiniteScore

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open Thermal Energy
variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def raw (q : Level) (i : Fin D.N) (z : Sample D) :=
  spinComponent D i z - meanComponent D q i z

def entry (q : Level) (i j : Fin D.N) (z : Sample D) :=
  spinHessian D q z.1 i j * (raw D q j z * raw D q i z)

lemma as_sum (q : Level) (z : Sample D) :
    markedCross D q q z = (∑ i, ∑ j, entry D q i j z) / (D.N:ℝ)^2 := by
  rw [markedCross_raw]
  congr 1
  let R := measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  change ⟪R,rawHessian D q z R⟫_ℝ = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_fieldHessian_components, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  rfl

lemma rawIntegrable (q : Level) (i j : Fin D.N) :
    Integrable (fun z => raw D q j z * raw D q i z) (physicalLaw D) := by
  have hm (k : Fin D.N) : Measurable (raw D q k) :=
    (spinComponent_measurable D k).sub (meanComponent_measurable D q k)
  have hb (k : Fin D.N) (z : Sample D) : |raw D q k z| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (spinComponent_abs_le D k z)
      (meanComponent_abs_le D q k z)).trans (by norm_num))
  apply Integrable.of_bound ((hm j).mul (hm i)).aestronglyMeasurable 4
  filter_upwards with z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact (mul_le_mul (hb j z) (hb i z) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma entry_int (q : Level) (i j : Fin D.N) :
    Integrable (entry D q i j) (physicalLaw D) := by
  have h := (spinHessian_entry_adapted D q i j).mono (vectorSpinPast_le _ _) le_rfl
  exact (rawIntegrable D q i j).bdd_mul h.aestronglyMeasurable
    (.of_forall (spinHessian_entry_bound D q i j))

lemma entry_projection (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) (i j : Fin D.N) :
    (physicalLaw D)[entry D q i j | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => spinHessian D q z.1 i j * spinCovariance D q z.1 j i := by
  have h := condExp_stronglyMeasurable_mul_of_bound (vectorSpinPast_le _ _)
    (spinHessian_entry_adapted D q i j).stronglyMeasurable (rawIntegrable D q i j)
    (D.N:ℝ) (.of_forall (spinHessian_entry_bound D q i j))
  refine h.trans ?_
  filter_upwards [spinResidualProduct_condExp D hN ht q j i] with z hz
  exact congrArg (fun r => spinHessian D q z.1 i j * r) hz

end
end SKSharp.Moving
