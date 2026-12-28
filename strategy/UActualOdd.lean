module
public import UTwiceTaggedReadout
public import SKUpper.Route.RawOddProducer
import all SKUpper.Route.RawOddProducer
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper FourPapersCommon
open scoped Classical ENNReal

namespace SKSharp
noncomputable section

open private oddNativeCutConstant oddNativeCutConstant_nonneg scalarCutCost_le oddBlocksOnNativeFork
  from SKUpper.Route.RawOddProducer

theorem actualSingleForkOdd {β : ℝ} (hβ : 1 < β) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ D : Trial, D.β = β → 2 ≤ D.N → VarianceClockGeometry D → VarianceClockMassTransport D →
        ∀ (S : SingleForkRealizedSourceV4 D) (q : Level), q < 1 →
          SingleForkOddBlocksOnShellV4 S q L := by
  let sep := reservedScalarSeparatedMomentV5 Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3
  obtain ⟨C,_hC,hsep⟩ := sep β hβ
  refine ⟨max C (oddNativeCutConstant β),(oddNativeCutConstant_nonneg β).trans (le_max_right _ _),?_⟩
  intro D hDB hn clock mass S q hq
  apply oddBlocksOnNativeFork clock mass S hq C (oddNativeCutConstant β) _
    (scalarCutCost_le hDB hn clock)
  intro H X b hb
  have hm := hsep D hDB hn clock mass 2 H X 0 1 {b} b (Finset.mem_singleton_self b)
    (fun e he hne => (hne (Finset.mem_singleton.mp he)).elim)
  rw [hb] at hm
  exact hm

end
end SKSharp
