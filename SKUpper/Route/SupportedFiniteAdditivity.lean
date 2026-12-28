module
public import SKUpper.Route.ScheduledReadoutPartition

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route.ScheduledMoveRows

variable {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {F : ScheduledAppends D I k}

theorem nativeValue_finset_of_supported {ι : Type*} (A : ScheduledMoveRows D F)
    (total : Readout F) (parts : ι → Readout F) (s : Finset ι)
    (ht : A.Supports total) (hp : ∀ j ∈ s, A.Supports (parts j))
    (decompose : ∀ (i : Fin A.rowCount) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)),
      z ∈ (A.cell i).occupied → (A.cell i).coefficient z ≠ 0 →
      let u := (A.cell i).firstMove z.1.1 z.1.2
      let v := (A.cell i).secondMove z.1.1 z.1.2 z.2
      total z.1.1 u v = ∑ j ∈ s, parts j z.1.1 u v)
    (x : I) : nativeValue F total x = ∑ j ∈ s, nativeValue F (parts j) x := by
  let μ := Measure.dirac x
  have h := (A.integral_weighted_native_eq_sum_of_paying μ (fun _ => 1) total parts s
    (Filter.Eventually.of_forall ht.expands) (fun i z hz hc _ => decompose i z hz hc)
    (fun j hj i => by simpa only [one_mul] using
      (hp j hj).integrableDensity i (A.rowMeasure μ i))).2
  simp only [one_mul] at h
  have eval (f : Readout F) (hf : A.Supports f) :
      (∫ y, nativeValue F f y ∂μ) = nativeValue F f x :=
    integral_dirac' _ _ hf.measurableNative.stronglyMeasurable
  rw [eval total ht] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  exact ((hp j hj).integral_native μ).symm.trans (eval _ (hp j hj))

end SKUpper.Route.ScheduledMoveRows
