module
public import SX.Short.Statements.OrderedZero

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedZero_of_parts (charts : ShortOrderedChartsStatement)
    (four : ShortOrderedFourStatement) (split : ShortOrderedSplitStatement)
    (rows : ShortOrderedZeroRowsStatement) (placed : ShortOrderedPlacedRowsStatement)
    (fibers : ShortOrderedFiberRowsStatement) (identityRows : ShortOrderedZeroIdentityStatement)
    (twigs : ShortOrderedTwigsStatement) (single : ShortOrderedSingleStatement)
    (box : ShortOrderedBoxStatement) (one : ShortOrderedOneSlotStatement)
    (both : ShortOrderedBothStatement) (either : ShortOrderedEitherStatement)
    (separate : ShortOrderedSeparateStatement) (shared : ShortOrderedSharedStatement)
    (coeff : ShortOrderedOldCoeffStatement) (old : ShortOrderedOldStatement)
    (total : ShortOrderedZeroSumStatement) (pay : ShortOrderedZeroPayStatement) :
    ShortOrderedZeroStatement := by
  intro norm twig s
  obtain ⟨c⟩ := charts 2 (by decide)
  obtain ⟨e,_⟩ := four c
  filter_upwards [twigs twig s,box s,one s,coeff s,total norm s,pay s] with k t b m a f g
  filter_upwards [t,b,m,a,f,g] with n ht hb hm ha hf hg
  intro d h good panels scalar
  have reg : d.AllRegular k := by
    intro u R o
    obtain ⟨w,hw⟩ := split u R o
    rcases hw with x|x|x|x|x|x
    · exact single d k good panels u R o w x
    · exact both d k good panels (hb d h good scalar) u R o w x
    · exact either d k good panels (hm d h good scalar) u R o w x
    · exact separate d k good panels scalar u R o w x
    · exact shared d k good panels scalar u R o w x
    · exact old d k good panels (ha d h good) u R o w x
  have ready := fibers d k good e (placed norm d k good e)
  have eq := identityRows d e (rows norm d k good e) ready
  exact hg d h good (hf d h good panels reg e eq (ht d h e))

end
end SKSharp
