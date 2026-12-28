module
public import SX.Short.Statements.PrimitivePanels
public import PlacementProduct
public import PlacementInnerSlots
public import ShortMixedStampedLinear
public import HeatCubicSlotFubini
public import HeatCubicSlotCharge
public import HeatCubicIntegratedBudget

namespace SKSharp.Short.Proofs

private theorem scaled_regular {F : SKSharp.Heat.Placement.Times → ℝ} (c : ℝ)
    (hF : SKSharp.Heat.Placement.Regular F) :
    SKSharp.Heat.Placement.Regular (fun σ => c * F σ) := by
  obtain ⟨C, hC, hB⟩ := hF.bound
  refine ⟨measurable_const.mul hF.meas, |c| * C, mul_nonneg (abs_nonneg c) hC, fun σ => ?_⟩
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB σ) (abs_nonneg c)

public theorem PrimitiveRouteVariation : SKSharp.Primitive.RouteVariationStatement := by
  intro β r o Z _hZ T d R hF hPR hSP k hPV
  unfold SKSharp.Primitive.Framework at hF
  obtain ⟨hS, -⟩ := hF
  unfold SKSharp.Primitive.PanelRegular at hPR
  unfold SKSharp.Primitive.SlotPrice at hSP
  unfold SKSharp.Primitive.PanelVariation at hPV
  unfold SKSharp.Primitive.RouteVariation
  have hfin : MeasureTheory.IsFiniteMeasure (SKUpper.freeMeasure r.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite r.D.profile.val r.D.s
  have hfamFin : MeasureTheory.IsFiniteMeasure d.χ := d.fin

  have hGb : ∀ z, SKSharp.Primitive.bounded o (d.G z) := fun z => (hS.2 z).2
  have hRead : ∀ (z : Z) (x : SKSharp.Primitive.oldTimes o),
      SKSharp.Heat.Placement.Regular (T.read R x (d.G z)) := by
    intro z x
    obtain ⟨B, hB0, hB⟩ := hPR.1 (d.G z) (hGb z)
    exact ⟨(hB x).1, B, hB0, (hB x).2⟩

  obtain ⟨hMeas, B, hB0, hBd⟩ := hPR.2 d hS

  have hId : ∀ z, SKSharp.Primitive.routeCost T d R z =
      SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
        (fun σ => T.moved d R z σ) R.freeSlots id := fun z =>
    (SKSharp.Heat.Placement.integrateSlots_sub (SKUpper.freeMeasure r.D) R.freeSlots _ _
      (hRead z (d.other z)) (hRead z (d.x z)) id).symm
  have hfun : SKSharp.Primitive.routeCost T d R =
      fun z => SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
        (fun σ => T.moved d R z σ) R.freeSlots id := funext hId

  have hMeasF : Measurable (fun z : Z => SKSharp.Heat.Placement.integrateSlots
      (SKUpper.freeMeasure r.D) (fun σ => T.moved d R z σ) R.freeSlots id) := by
    have H := SKSharp.Heat.Placement.measurable_integrateSlots_family (SKUpper.freeMeasure r.D)
      R.freeSlots (Function.uncurry (T.moved d R)) hMeas
    have hm := H.comp ((measurable_id (α := Z)).prodMk
      (measurable_const (a := (id : SKSharp.Heat.Placement.Times))))
    exact hm

  have hIntF : MeasureTheory.Integrable (SKSharp.Primitive.routeCost T d R) d.χ := by
    rw [hfun]
    refine MeasureTheory.Integrable.of_bound hMeasF.aestronglyMeasurable
      ((SKUpper.freeMeasure r.D).real Set.univ ^ R.freeSlots.length * B) (.of_forall fun z => ?_)
    exact SKSharp.Heat.Placement.integrateSlots_norm_le (SKUpper.freeMeasure r.D) R.freeSlots
      (fun σ => T.moved d R z σ) hB0 (hBd z) id

  have hc0 : (0:ℝ) ≤ 82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e := by
    have hp : (0:ℝ) ≤ SKSharp.Primitive.price o k := pow_nonneg (by norm_num) _
    have ha : (0:ℝ) ≤ SKSharp.Primitive.amount o :=
      mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) ha) d.he

  have hLA : SKSharp.UpperFlank.listAbs d.χ (SKSharp.Primitive.routeCost T d R) ≤
      82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e * (4 * r.V) := by
    rw [hfun]
    unfold SKSharp.UpperFlank.listAbs
    calc (∫ z, |SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
            (fun σ => T.moved d R z σ) R.freeSlots id| ∂d.χ)
        ≤ SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
            (fun τ => ∫ x, |T.moved d R x τ| ∂d.χ) R.freeSlots id :=
          SKSharp.Heat.Placement.integrateSlots_abs_fubini (ν := SKUpper.freeMeasure r.D) d.χ
            R.freeSlots (Function.uncurry (T.moved d R)) hMeas (C := B) hB0
            (fun p => hBd p.1 p.2) id
      _ ≤ SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
            (fun τ => (82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e) *
              SKSharp.Primitive.total o R τ) R.freeSlots id :=
          SKSharp.Heat.Placement.integrateSlots_mono (SKUpper.freeMeasure r.D) R.freeSlots
            (fun τ => ∫ x, |T.moved d R x τ| ∂d.χ)
            (fun τ => (82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e) *
              SKSharp.Primitive.total o R τ)
            (fun τ => MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
            (scaled_regular (82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e)
              (SKSharp.Heat.Sites.frozenReplicaTotal_regular r.D r.ht.1 R.tree
                (SKSharp.Primitive.marksA o) 1))
            (fun τ => (hPV τ).2) id
      _ = (82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e) *
            SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure r.D)
              (SKSharp.Primitive.total o R) R.freeSlots id :=
          SKSharp.Heat.Placement.integrateSlots_factor (SKUpper.freeMeasure r.D) R.freeSlots
            (fun _ => 82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e)
            (SKSharp.Primitive.total o R) (fun _ _ _ _ => rfl) id
      _ ≤ (82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e) * (4 * r.V) :=
          mul_le_mul_of_nonneg_left hSP hc0

  have hnn := SKSharp.UpperFlank.listAbs_nonneg d.χ (SKSharp.Primitive.routeCost T d R)
  have key : 82 * SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e * (4 * r.V)
      = 328 * (SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e * r.V) := by
    ring
  have hX : 0 ≤ SKSharp.Primitive.price o k * SKSharp.Primitive.amount o * d.e * r.V := by
    linarith
  exact ⟨hIntF, by linarith⟩

end SKSharp.Short.Proofs
