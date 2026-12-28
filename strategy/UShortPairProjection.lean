module
public import UShortPinMatrix
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private integral_eq_sum_cells from SKUpper.W.K_II_10_2_ceb111db07fc.Main

def pinPairCell {X I : Type*} (κ κNext : X → I) (i j : I) : Set X :=
  {z | κ z = i ∧ κNext z = j}

theorem pinPairCell_measurable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] {κ κNext : X → I} (hκ : Measurable κ) (hNext : Measurable κNext) (i j : I) :
    MeasurableSet (pinPairCell κ κNext i j) :=
  (hκ (measurableSet_singleton i)).inter (hNext (measurableSet_singleton j))

theorem pinPairCell_row {X I : Type*} [MeasurableSpace X] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (χ : Measure X) [IsFiniteMeasure χ]
    {κ κNext : X → I} (hκ : Measurable κ) (hNext : Measurable κNext) (i : I) :
    ∑ j, χ.real (pinPairCell κ κNext i j) = χ.real {z | κ z = i} := by
  classical
  let s := {z | κ z = i}
  have hs : MeasurableSet s := hκ (measurableSet_singleton i)
  have h := sum_measureReal_preimage_singleton (μ:=χ.restrict s) Finset.univ
    (f:=κNext) (fun j _ => hNext (measurableSet_singleton j))
  rw [show κNext ⁻¹' (↑(Finset.univ : Finset I) : Set I) = univ by simp,
    measureReal_restrict_apply_univ] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h
  rw [MeasureTheory.measureReal_restrict_apply' hs]
  congr 1
  ext z
  exact and_comm

theorem pinPairCell_col {X I : Type*} [MeasurableSpace X] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (χ : Measure X) [IsFiniteMeasure χ]
    {κ κNext : X → I} (hκ : Measurable κ) (hNext : Measurable κNext) (j : I) :
    ∑ i, χ.real (pinPairCell κ κNext i j) = χ.real {z | κNext z = j} := by
  rw [← pinPairCell_row χ hNext hκ j]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext z
  exact and_comm

theorem pinPairCell_signed_coeff {X I : Type*} [MeasurableSpace X] (χ : Measure X) [IsFiniteMeasure χ]
    (κ κNext : X → I) {w : X → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1) (i j : I) :
    |∫ z in pinPairCell κ κNext i j, w z ∂χ| ≤ χ.real (pinPairCell κ κNext i j) := by
  let S := pinPairCell κ κNext i j
  have hi : Integrable (fun z => |w z|) (χ.restrict S) :=
    Integrable.of_bound hw.abs.aestronglyMeasurable 1 (.of_forall fun z =>
      by rw [Real.norm_eq_abs,abs_abs]; exact hW z)
  change |∫ z, w z ∂χ.restrict S| ≤ χ.real S
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono hi (integrable_const (1:ℝ)) hW
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using h

theorem pinPairCell_integral {X I : Type*} [MeasurableSpace X] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (χ : Measure X) [IsFiniteMeasure χ]
    {κ κNext : X → I} (hκ : Measurable κ) (hNext : Measurable κNext)
    {w : X → ℝ} (hw : Integrable w χ) (F : I → I → ℝ) :
    (∫ z, w z*F (κ z) (κNext z) ∂χ) =
      ∑ i, ∑ j, (∫ z in pinPairCell κ κNext i j, w z ∂χ)*F i j := by
  classical
  let ℓ (z : X) := (κ z,κNext z)
  have hℓ : Measurable ℓ := hκ.prodMk hNext
  let G (p : I×I) := F p.1 p.2
  have hG : Measurable G := measurable_of_finite G
  let f (z : X) := w z*G (ℓ z)
  have hb (z : X) : ‖G (ℓ z)‖ ≤ ∑ p, ‖G p‖ :=
    Finset.single_le_sum (fun p _ => norm_nonneg (G p)) (Finset.mem_univ (ℓ z))
  have hf : Integrable f χ := by
    apply (hw.norm.mul_const (∑ p, ‖G p‖)).mono'
      (hw.aestronglyMeasurable.mul (hG.comp hℓ).aestronglyMeasurable)
    exact .of_forall fun z => by
      change ‖w z*G (ℓ z)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  change (∫ z, f z ∂χ) = _
  rw [integral_eq_sum_cells hℓ hf,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : {z | ℓ z = (i,j)} = pinPairCell κ κNext i j := by
    ext z
    exact Prod.mk_inj
  rw [hs,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (pinPairCell_measurable hκ hNext i j)] with z hz
  change κ z = i ∧ κNext z = j at hz
  change w z*F (κ z) (κNext z) = _
  rw [hz.1,hz.2]

theorem pinPairCell_energy_sum {I : Type*} [Fintype I] (m : I → I → ℝ) (H : ℝ)
    (x e : I → ℝ) :
    (∑ i, pinMatrixEnergy m H x i*e i) =
      ∑ i, ∑ j, m i j*((x j)^2*e i+H^2*e j) := by
  unfold pinMatrixEnergy
  simp_rw [add_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  congr 1
  exact Finset.sum_comm

end
end SKSharp.UpperFlank
