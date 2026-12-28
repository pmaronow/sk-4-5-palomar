module
public import UShortPinProduct
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set

namespace SKSharp.UpperFlank
noncomputable section

open private integral_eq_sum_cells from SKUpper.W.K_II_10_2_ceb111db07fc.Main

def labelMass {X I : Type*} [MeasurableSpace X] (χ : Measure X)
    (κ : X → I) (i : I) : ℝ := χ.real (κ ⁻¹' {i})

def labelCoefficient {X I : Type*} [MeasurableSpace X] (χ : Measure X)
    (κ : X → I) (w : X → ℝ) (i : I) : ℝ := ∫ x in κ ⁻¹' {i},w x ∂χ

theorem labelCoefficient_le {X I : Type*} [MeasurableSpace X] (χ : Measure X) [IsFiniteMeasure χ]
    (κ : X → I) {w : X → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1) (i : I) :
    |labelCoefficient χ κ w i| ≤ labelMass χ κ i := by
  let S := κ ⁻¹' {i}
  have hi : Integrable (fun z => |w z|) (χ.restrict S) :=
    Integrable.of_bound hw.abs.aestronglyMeasurable 1 (.of_forall fun z =>
      by rw [Real.norm_eq_abs,abs_abs]; exact hW z)
  change |∫ z, w z ∂χ.restrict S| ≤ χ.real S
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono hi (integrable_const (1:ℝ)) hW
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using h

theorem labelMass_slot {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [MeasurableSpace (J→I)] [MeasurableSingletonClass (J→I)]
    (χ : Measure X) [IsFiniteMeasure χ] {κ : X → J→I} (hκ : Measurable κ) (j : J) (i : I) :
    (∑ l : J→I, if l j=i then labelMass χ κ l else 0) = χ.real {z | κ z j=i} := by
  classical
  let s := Finset.univ.filter (fun l : J→I => l j=i)
  have hs : κ ⁻¹' (↑s : Set (J→I)) = {z | κ z j=i} := by ext z; simp [s]
  rw [← hs,← sum_measureReal_preimage_singleton (μ:=χ) s (fun l _ => hκ (measurableSet_singleton l))]
  simp only [s,Finset.sum_filter]
  rfl

theorem labelIntegral {X I : Type*} [MeasurableSpace X] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (χ : Measure X) [IsFiniteMeasure χ]
    {κ : X → I} (hκ : Measurable κ) {w : X → ℝ} (hw : Integrable w χ) (F : I → ℝ) :
    (∫ z,w z*F (κ z) ∂χ) = ∑ i,labelCoefficient χ κ w i*F i := by
  let f (z : X) := w z*F (κ z)
  have hF : Measurable F := measurable_of_finite F
  have hf : Integrable f χ := by
    apply (hw.norm.mul_const (∑ i,‖F i‖)).mono'
      (hw.aestronglyMeasurable.mul (hF.comp hκ).aestronglyMeasurable)
    refine .of_forall fun z => ?_
    change ‖w z*F (κ z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => norm_nonneg (F i)) (Finset.mem_univ (κ z))) (norm_nonneg _)
  change (∫ z,f z ∂χ) = _
  rw [integral_eq_sum_cells hκ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold labelCoefficient
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((hκ (measurableSet_singleton i)) : MeasurableSet {z | κ z=i})] with z hz
  change w z*F (κ z) = w z*F i
  exact congrArg (fun u => w z*F u) hz

theorem pinProductEnergy_read {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : (J→I) → ℝ) (φ : J → ℝ → ℝ) (b : J → ℝ) (x e : I → ℝ) :
    (∑ i,pinProductEnergy m φ b x i*e i) =
      ∑ l : J→I,m l*(∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k (x (l k))))^2*e (l j)) := by
  unfold pinProductEnergy
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem (l j) (Finset.mem_univ _)]
  · simp [mul_assoc]
  · intro i _ hi
    simp [hi.symm]

end
end SKSharp.UpperFlank
