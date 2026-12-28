module
public import SX.Short.Statements.PrimitivePanels
import HeatCubicFrozen
import HeatCubicIntegratedBudget
import LowerReplicaMoments
import PlacementFlatten
import UPhysicalRoot
import SKUpper.Geometry.Reserves

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem freeMass_le_one (D : SKUpper.Trial) :
    (SKUpper.freeMeasure D).real Set.univ ≤ 1 := by
  rw [SKUpper.freeMeasure_real_univ_reserve D]
  linarith [D.floorRange.1]

private theorem evenOne_eq_variance (D : SKUpper.Trial) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    SKSharp.Heat.Sites.evenReplicaCharge D 1 q = SKSharp.replicaVariance D q := by
  unfold SKSharp.Heat.Sites.evenReplicaCharge
  simpa only [Nat.mul_one] using SKSharp.replica_centered_second D hρ q

private theorem evenOne_integral (D : SKUpper.Trial) (hρ : 0 < D.ρ) :
    (∫ q, SKSharp.Heat.Sites.evenReplicaCharge D 1 q ∂(SKUpper.freeMeasure D)) =
      SKSharp.shortFreeVariance D :=
  integral_congr_ae (ae_of_all _ fun q => evenOne_eq_variance D hρ q)

private theorem shortFreeVariance_nonneg (D : SKUpper.Trial) :
    0 ≤ SKSharp.shortFreeVariance D := by
  show 0 ≤ ∫ q, SKSharp.replicaVariance D q ∂(SKUpper.freeMeasure D)
  exact integral_nonneg fun q => SKSharp.replicaVariance_nonneg D q

public theorem PrimitiveSlotPrice : SKSharp.Primitive.SlotPriceStatement := by
  intro β r o T R hR
  unfold SKSharp.Primitive.SlotPrice
  have hfilt := List.mem_filter.mp hR
  have hfree : SKSharp.Primitive.allFree o R := of_decide_eq_true hfilt.2
  have hnodup : R.freeSlots.Nodup :=
    SKSharp.Heat.Placement.freeSlots_unique T.unused hfilt.1
  have hD : 0 < r.D.ρ := r.ht.1
  have hm : (SKUpper.freeMeasure r.D).real Set.univ ≤ 1 := freeMass_le_one r.D
  have : IsFiniteMeasure (SKUpper.freeMeasure r.D) := SKUpper.freeMeasure_finite_reserve r.D
  have hcard : ((SKSharp.Primitive.marksA o).card : ℝ) ≤ 4 := by
    have h := Finset.mem_Icc.mp o.bound
    show ((Finset.range o.a).card : ℝ) ≤ 4
    rw [Finset.card_range]
    exact_mod_cast h.2
  have hnn : 0 ≤ SKSharp.shortFreeVariance r.D := shortFreeVariance_nonneg r.D
  have key : ∀ σ, SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
      (SKSharp.Primitive.total o R) R.freeSlots σ ≤ 4 * r.V := by
    intro σ
    have h1 := SKSharp.Heat.Sites.integrateSlots_frozenReplicaTotal_le r.D hD
      (SKUpper.freeMeasure r.D) hm R.freeSlots hnodup R.tree (SKSharp.Primitive.marksA o)
      (fun i hi => hfree i hi) σ 1
    calc _ ≤ _ := h1
      _ = ((SKSharp.Primitive.marksA o).card : ℝ) * SKSharp.shortFreeVariance r.D := by
          rw [evenOne_integral r.D hD]
      _ ≤ 4 * SKSharp.shortFreeVariance r.D := mul_le_mul_of_nonneg_right hcard hnn
  exact key id

end SKSharp.Short.Proofs
