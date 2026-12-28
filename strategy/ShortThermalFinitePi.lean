module
public import ShortThermalForkProduct
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {I α S : Type*} [Fintype I] [MeasurableSpace α]
  [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]

def finitePiKernel (K : I → Kernel α S) [∀ i, IsMarkovKernel (K i)] : Kernel α (I → S) where
  toFun z := Measure.pi fun i => K i z
  measurable' := Measure.measurable_of_measurable_coe _ fun A _ => by
    let s := A.toFinite.toFinset
    have meas (w : I → S) : Measurable (fun z => Measure.pi (fun i => K i z) {w}) := by
      simp_rw [Measure.pi_singleton]
      exact Finset.measurable_prod _ fun i _ => (K i).measurable_coe (measurableSet_singleton _)
    have eq (z : α) : Measure.pi (fun i => K i z) A =
        ∑ w ∈ s, Measure.pi (fun i => K i z) {w} := by
      rw [sum_measure_singleton, Set.Finite.coe_toFinset]
    simpa only [eq] using Finset.measurable_sum s (fun w _ => meas w)

theorem finitePiKernel_apply (K : I → Kernel α S) [∀ i, IsMarkovKernel (K i)] (z : α) :
    finitePiKernel K z = Measure.pi fun i => K i z := rfl

instance (K : I → Kernel α S) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (finitePiKernel K) :=
  ⟨fun z => by rw [finitePiKernel_apply]; infer_instance⟩

end
end SKSharp.Heat
