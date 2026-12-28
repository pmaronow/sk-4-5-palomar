module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

public theorem PrimitiveRouteValue : SKSharp.Primitive.RouteValueStatement := by
  unfold SKSharp.Primitive.RouteValueStatement
  intro β r o T R hR hP hS k hV
  unfold SKSharp.Primitive.PanelRegular at hP
  unfold SKSharp.Primitive.SlotPrice at hS
  unfold SKSharp.Primitive.PanelValue at hV
  unfold SKSharp.Primitive.RouteValue
  intro x hx G hG
  show |SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D) (T.read R x G) R.freeSlots id|
    ≤ 512 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * r.V
  have hfin : MeasureTheory.IsFiniteMeasure (SKUpper.freeMeasure r.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  obtain ⟨B, hB, hxB⟩ := hP.1 G hG
  have hreg : SKSharp.Heat.Placement.Regular (T.read R x G) :=
    ⟨(hxB x).1, B, hB, fun σ => (hxB x).2 σ⟩
  have hM : SKSharp.Heat.Placement.Regular
      (fun σ => (SKSharp.Primitive.price o k * SKSharp.Primitive.amount o) *
        SKSharp.Primitive.total o R σ) :=
    SKSharp.Heat.Placement.regular_mul
      (F := fun _ => SKSharp.Primitive.price o k * SKSharp.Primitive.amount o)
      (G := SKSharp.Primitive.total o R)
      (SKSharp.Heat.Placement.regular_const _)
      (SKSharp.Heat.Sites.frozenReplicaTotal_regular r.D r.ht.1 R.tree
        (SKSharp.Primitive.marksA o) 1)
  have hsub : ∀ σ, |T.read R x G σ| ≤
      SKSharp.Primitive.price o k * SKSharp.Primitive.amount o *
        SKSharp.Primitive.total o R σ :=
    fun σ => hV x hx G hG σ
  have habs := SKSharp.Heat.Placement.integrateSlots_abs_le (ν := SKUpper.freeMeasure r.D)
    hreg R.freeSlots id
  have hmon := SKSharp.Heat.Placement.integrateSlots_mono (SKUpper.freeMeasure r.D) R.freeSlots
    (fun τ => |T.read R x G τ|)
    (fun σ => SKSharp.Primitive.price o k * SKSharp.Primitive.amount o *
      SKSharp.Primitive.total o R σ)
    (fun σ => abs_nonneg _) hM hsub id
  have hfac := SKSharp.Heat.Placement.integrateSlots_factor (SKUpper.freeMeasure r.D) R.freeSlots
    (fun _ => SKSharp.Primitive.price o k * SKSharp.Primitive.amount o)
    (SKSharp.Primitive.total o R) (fun _ _ _ _ => rfl) id
  have hX0 : 0 ≤ SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
      (SKSharp.Primitive.total o R) R.freeSlots id :=
    SKSharp.Heat.Placement.integrateSlots_nonneg (SKUpper.freeMeasure r.D) R.freeSlots
      (SKSharp.Primitive.total o R)
      (fun σ => SKSharp.Heat.Sites.frozenReplicaTotal_nonneg r.D R.tree
        (SKSharp.Primitive.marksA o) σ 1) id
  have hc : 0 ≤ SKSharp.Primitive.price o k * SKSharp.Primitive.amount o :=
    mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg o.nonneg (pow_nonneg o.pos.le _))
  have h1 := (habs.trans hmon).trans_eq hfac
  calc _ ≤ _ := h1
    _ ≤ (SKSharp.Primitive.price o k * SKSharp.Primitive.amount o) * (4 * r.V) :=
        mul_le_mul_of_nonneg_left hS hc
    _ ≤ (SKSharp.Primitive.price o k * SKSharp.Primitive.amount o) * (512 * r.V) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = 512 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * r.V := by ring

end SKSharp.Short.Proofs
