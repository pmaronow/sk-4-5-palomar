module
public import SX.Short.Statements.OrderedDelay

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedPrescribed_of_parts (innovation : ShortOrderedInnovationStatement)
    (powers : ShortOrderedLocalPowersStatement) (valid : ShortOrderedValidStatement)
    (prune : ShortOrderedPruningStatement) (sectionCost : ShortOrderedSectionCostStatement)
    (cross : ShortOrderedCrossCostStatement) (young : ShortOrderedYoungStatement) :
    ShortOrderedPrescribedStatement := by
  intro s
  filter_upwards [innovation s,powers s,valid s,prune s,young s] with k a b c e f
  filter_upwards [a,b,c,e,f] with n ha hb hc he hf
  intro d h good scalar
  have delay : d.Delayed k := by
    intro t
    obtain ⟨E,hE⟩ := ha d h good t
    exact ⟨d.delayData k E,hc d h good (hb d h good) t E hE⟩
  intro l chart
  exact hf d h good scalar (cross d k good (sectionCost d k good delay (he d h good))) chart

end
end SKSharp
