module
public import SX.Expand.Statements.Chart

namespace SKSharp.Expand.Proofs

open MeasureTheory Set Filter SKUpper

public theorem SupportMany : SKSharp.ExpSupportManyStatement := by
  intro D hD q hq W hW
  by_contra hcon
  have hfin : (W ∩ (Ioo (0:Level) 1 ∩ freeSupport D)).Finite := Set.not_infinite.mp hcon
  have : NullSingletonClass (freeMeasure D) := ⟨hD⟩
  have hsupp : q ∈ (freeMeasure D).support := hq.2
  have hU : W ∩ Ioo (0:Level) 1 ∈ nhds q :=
    Filter.inter_mem hW (Ioo_mem_nhds hq.1.1 hq.1.2)
  have hpos : 0 < freeMeasure D (W ∩ Ioo (0:Level) 1) :=
    (Measure.mem_support_iff_forall q).1 hsupp _ hU
  have hae : ∀ᵐ x ∂(freeMeasure D), x ∈ freeSupport D := Measure.support_mem_ae
  have hsub : W ∩ Ioo (0:Level) 1 ≤ᵐ[freeMeasure D] (W ∩ (Ioo (0:Level) 1 ∩ freeSupport D)) := by
    filter_upwards [hae] with x hx
    intro hxU
    exact ⟨hxU.1, hxU.2, hx⟩
  have hle := measure_mono_ae hsub
  have hz : freeMeasure D (W ∩ (Ioo (0:Level) 1 ∩ freeSupport D)) = 0 :=
    Set.Finite.measure_zero hfin (freeMeasure D)
  rw [hz] at hle
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

end SKSharp.Expand.Proofs
