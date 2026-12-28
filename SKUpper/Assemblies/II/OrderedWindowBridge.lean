module
public import SKUpper.Statements.II.RestrictedWindows
public import SKUpper.Statements.V.OrderedWindowIdentity

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem fixedOrderedWindowComparisons_of_orderedWindowIdentity :
    OrderedWindowIdentityStatement → FixedOrderedWindowComparisonsStatement := by
  intro h D hN hβ hρ q left right hleft hright
  obtain ⟨_, _, hupper, hlower⟩ := (h.1 D hN hβ hρ).2 left right q ⟨hleft, hright⟩
  filter_upwards [hupper, hlower] with z upper lower
  have nonneg : 0 ≤ windowFlankDistance D left q z :=
    integral_nonneg (fun _ => sq_nonneg _)
  change selfOverlap D q z ≤ windowMean D right +
    projectedWindowScore D q right z at upper
  change windowFlankDistance D left q z =
    selfOverlap D q z - windowMean D left - projectedWindowScore D q left z at lower
  unfold centeredSelf
  constructor <;> linarith

end SKUpper
