module
public import SKUpper.Route.ProtectedPartitionExhaustion
import all SKUpper.Assemblies.VI.ReservedClassTermTransportV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.III.ReservedPrivateForkMomentV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route

open private ReservedClassTermRelabelV6.measurable_physicalComponentTestV6
  from SKUpper.Assemblies.VI.ReservedClassTermTransportV6
open private physicalProtectedPart_abs_leV4 physicalPairPart_abs_leV4
  from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private physicalSummandLaw_probability from SKUpper.Assemblies.III.ReservedPrivateForkMomentV6

theorem protectedRecordPart_bound {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (a b : OverlapPart) (p : ProtectedPart)
    (y : ObservedTreeSample D.N X.arity 3) :
    |ProtectedReuseChoiceV2.physicalPartTest D q X a b p y| ≤ 16 := by
  unfold ProtectedReuseChoiceV2.physicalPartTest
  simp only [abs_mul]
  have h₀ := physicalProtectedPart_abs_leV4 q X y p
  have h₁ := physicalPairPart_abs_leV4 D X.history.original X.first y.1 y.2.1 (y.2.2 1) a
  have h₂ := physicalPairPart_abs_leV4 D X.history.original X.second y.1 y.2.1 (y.2.2 2) b
  exact (mul_le_mul (mul_le_mul h₀ h₁ (abs_nonneg _) (by norm_num)) h₂
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem integrable_protectedRecordPart {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (a b : OverlapPart) (p : ProtectedPart) :
    Integrable (ProtectedReuseChoiceV2.physicalPartTest D q X a b p) (physicalSummandLaw D X 2 3) := by
  let _ := physicalSummandLaw_probability (D := D) X
  exact Integrable.of_bound (ReservedClassTermRelabelV6.measurable_physicalComponentTestV6 D q X a b p).aestronglyMeasurable 16
    (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).symm ▸ protectedRecordPart_bound q X a b p y)

theorem partitionIntegrability_of_appendRows {D : Trial} (p q : Level) (A : ConnectedAppends D 4)
    (phase : Bool)
    (components : ∀ c, ProtectedReuseChoiceV2.AppendIntegrable A
      (ProtectedReuseChoiceV2.componentPayoff D q A phase c))
    (repeated : ProtectedReuseChoiceV2.AppendIntegrable A (ProtectedReuseChoiceV2.repeatedPayoff D A
      (fun _ _ => True) (rawReuseMoment D q A)))
    (unmarked : ProtectedReuseChoiceV2.AppendIntegrable A (ProtectedReuseChoiceV2.unmarkedPayoff D q A))
    (reuse : ∀ c, ProtectedReuseChoiceV2.AppendIntegrable A
      (ProtectedReuseChoiceV2.reusePieces D p q A phase c)) :
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A phase :=
  ⟨fun u v a b P => integrable_protectedRecordPart q (A.summand u v) a b P,
    components, repeated, unmarked, reuse⟩

end SKUpper.Route
