module
public import SX.Short.Statements.OrderedHigh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedHigh_of_parts (charts : ShortOrderedChartsStatement)
    (prescribed : ShortOrderedPrescribedStatement) (fresh : ShortOrderedFreshStatement)
    (highTrace : ShortOrderedHighTraceStatement) (freshTrace : ShortOrderedFreshTraceStatement)
    (sum : ShortOrderedTaylorSumStatement) (pay : ShortOrderedHighPayStatement)
    (sites : ShortOrderedSitesStatement) (scaled : ShortOrderedScaledStatement)
    (restore : ShortOrderedRestoreStatement) (correction : ShortOrderedCorrectionStatement) :
    ShortOrderedHighStatement := by
  intro norm growth expand errors s
  filter_upwards [prescribed s,sum norm charts s,pay s,sites growth expand errors s,
    restore s,correction norm s] with k a b c e f g
  filter_upwards [a,b,c,e,f,g] with n ha hb hc he hf hg
  intro d h good panels scalar
  have bound := hb d h good panels (highTrace norm d k good) (freshTrace norm d k good)
    (ha d h good scalar) (fresh d k good panels scalar)
  exact ⟨hc d h good bound,hf d h good (he d h good) (scaled norm expand d k good),hg d h good⟩

end
end SKSharp
