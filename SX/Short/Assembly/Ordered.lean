module
public import SX.Short.Statements.OrderedTotal

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedRemainder_of_parts (inputs : ShortOrderedInputsStatement)
    (panels : ShortOrderedPanelsStatement) (current : ShortOrderedCurrentStatement)
    (zero : ShortOrderedZeroStatement) (slope : ShortOrderedSlopeStatement)
    (high : ShortOrderedHighStatement) (growth : ShortGrowthStatement)
    (combine : ShortOrderedCombineStatement) (inflate : ShortOrderedInflateStatement) :
    ShortOrderedRemainderStatement := by
  intro norm expand move errors _exterior twig s
  filter_upwards [inputs norm s, panels s, current norm move errors s, zero norm twig s,
    slope norm move s, high norm growth expand errors s, inflate] with k a b c e f g liftPrice
  filter_upwards [a,b,c,e,f,g] with n ha hb hc he hf hg
  intro x h m hm size ht clock T ready π pair
  let d : ShortOrderedData s n := ⟨x,⟨m,hm,size,ht,clock,T,ready⟩,π,pair⟩
  have good := ha d h
  obtain ⟨p,w⟩ := hb d h good
  obtain ⟨gate,two⟩ := hc d h good
  obtain ⟨taylor,rest,corr⟩ := hg d h good p w
  obtain ⟨hi,bound⟩ := combine d k good (he d h good p w) gate two taylor rest corr
    (hf d h good p)
  exact ⟨hi, (integral_mono hi hi.abs (fun z => le_abs_self (d.total z))).trans
    (bound.trans (liftPrice d good))⟩

end
end SKSharp
