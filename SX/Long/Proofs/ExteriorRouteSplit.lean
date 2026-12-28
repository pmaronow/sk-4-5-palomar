module
public import SX.Long.Statements.ExteriorMotion
public import HeatTwoRouteDelta
public import HeatTwoRoutePrice
public import HeatTwoRouteBound
public import HeatCombPanel
public import HeatCubicPanelClock
public import HeatCubicPanelMotion
public import UShortClip
public import UQClipExterior

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long.Proofs
noncomputable section
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Long SKSharp.Long.Exterior

private theorem panelAt_update_pivot {X : Type} (T : CompactTree X) {p : ClockLevel}
    (hp : p ∈ T.forkNodes) (τ σ : Times) (x : ClockLevel) :
    panelAt T (Function.update τ p x) σ = Function.update (panelAt T τ σ) p x := by
  funext q
  by_cases hq : q = p
  · simp [hq, panelAt_of_mem _ _ _ hp]
  · rw [Function.update_of_ne hq]
    by_cases hm : q ∈ T.forkNodes
    · rw [panelAt_of_mem _ _ _ hm, panelAt_of_mem _ _ _ hm, Function.update_of_ne hq]
    · rw [panelAt_of_nmem _ _ _ hm, panelAt_of_nmem _ _ _ hm]

private theorem clocks_measurable (f : Exterior.Panel) :
    Measurable (fun z : LongList => f.clocks z) := by
  unfold Exterior.Panel.clocks
  have h1 : Measurable (fun z : LongList => Function.update (id : Times) f.old z.2) :=
    (measurable_update' (a := f.old)).comp (measurable_const.prodMk measurable_snd)
  exact (measurable_update' (a := f.pivot)).comp (h1.prodMk measurable_fst)

private theorem atPair_measurable (f : Exterior.Panel) :
    Measurable (fun z : LongList => f.atPair z) := by
  have h := panelAt_measurable f.base (fun z : LongList => f.clocks z) (clocks_measurable f)
  have h2 : Measurable (fun z : LongList => (z, (Function.update (id : Times) 0 0 : Times))) :=
    measurable_id.prodMk measurable_const
  exact h.comp h2

private theorem atPair_split (f : Exterior.Panel) (y : Level) (z : LongList) :
    f.atPair z = Function.update (f.atPair (y, z.2)) f.pivot z.1 := by
  have hp : f.pivot ∈ f.base.forkNodes := history_pivot
  have hc : f.clocks z = Function.update (f.clocks (y, z.2)) f.pivot z.1 := by
    simp [Exterior.Panel.clocks, Function.update_idem]
  unfold Exterior.Panel.atPair rootPanelAt
  rw [hc, panelAt_update_pivot _ hp]

private theorem route_pointwise (d : Row) (w : Exterior.Job) (y : Level) (z : LongList) :
    Exterior.route d w.f w.r z - Exterior.route d w.f w.r (y, z.2) =
      integrateSlots (freeMeasure d.D)
          (routeResidual d.D d.ht.1 d.Q Exterior.a Exterior.b (Exterior.oldClip d z) w.r
            w.f.i w.f.j w.f.pivot z.1) w.r.freeSlots (w.f.atPair (y, z.2)) +
        integrateSlots (freeMeasure d.D)
          (pairMovement d.D d.ht.1 d.Q Exterior.a Exterior.b (Exterior.oldClip d z) w.r
            w.f.i w.f.j w.f.pivot z.1) w.r.freeSlots (w.f.atPair (y, z.2)) := by
  have hU : Unused 0 w.f.base w.f.slots := w.f.comb.fresh
  have hR : w.r ∈ routes 0 w.f.slots w.f.base := (List.mem_filter.mp w.mem).1
  have hp : w.f.pivot ∈ w.f.base.forkNodes := history_pivot
  unfold Exterior.route
  rw [atPair_split w.f y z]
  exact pairRoute_delta d.D d.ht.1 d.Q Exterior.a Exterior.b (Exterior.oldClip d z) hU hR
    w.f.i w.f.j hp z.1 (w.f.atPair (y, z.2))

private theorem H_nonneg (d : Row) : 0 ≤ d.H := by
  unfold Row.H rankWidth
  apply mul_nonneg
  · unfold Row.r radius
    positivity
  · unfold Row.A
    exact Real.rpow_nonneg (div_nonneg d.ht.1.le (by unfold hardStart; positivity)) _

private theorem centered_measurable (d : Row) (σ τ : Fin d.D.N → Bool) :
    Measurable (fun q : Level => centeredPairClipAt d.D d.H q σ τ) := by
  have hE : Measurable (fun q : Level => expectedSelfOverlap d.D q) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap (n := d.D.N) d.D.profile.val d.D.β
      (oldTime d.D) d.D.s (oldTimeBound d.D)).measurable
  have hclip : Measurable (fun x : ℝ => SKUpper.clip d.H x) := by
    unfold SKUpper.clip
    exact (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hM : Measurable (fun q : Level => clipMeanAt d.D d.H q) :=
    clipMeanAt_measurable d.D d.ht.1 d.H
  unfold centeredPairClipAt
  exact (hclip.comp (measurable_const.sub hE)).sub hM

public theorem ExteriorRouteSplit : SKSharp.Long.Exterior.RouteSplitStatement := by
  intro d w hs
  have : IsFiniteMeasure d.π := hs.finite
  have hH := H_nonneg d
  have hC : (0:ℝ) ≤ 2 * d.H := by linarith
  have hl : Measurable w.l := w.lower.1
  have hbot : Measurable (fun z : LongList => (w.l z, z.2)) := hl.prodMk measurable_snd
  have hat : Measurable (fun z : LongList => w.f.atPair z) := atPair_measurable w.f
  have hatb : Measurable (fun z : LongList => w.f.atPair (w.l z, z.2)) :=
    (atPair_measurable w.f).comp hbot
  have hgb : ∀ (x : LongList) ω, |Exterior.oldClip d x ω| ≤ 2 * d.H :=
    fun x ω => centeredPairClipAt_bound d.D hH x.2 _ _
  have hgm : ∀ ω, Measurable (fun x : LongList => Exterior.oldClip d x ω) :=
    fun ω => (centered_measurable d _ _).comp measurable_snd
  have hR : w.r ∈ routes 0 w.f.slots w.f.base := (List.mem_filter.mp w.mem).1
  have hShift : Integrable (w.shift d) d.π := by
    have h := pairMovement_integrable (χ := d.π) (g := fun x => Exterior.oldClip d x)
      (t := fun x : LongList => x.1) (Ξ := fun z => w.f.atPair (w.l z, z.2))
      d.D d.ht.1 d.Q Exterior.a Exterior.b (C := 2 * d.H) hC hgb hgm w.f.i w.f.j hR
      w.f.pivot measurable_fst hatb
    exact h
  have hRoute : Integrable (fun z => Exterior.route d w.f w.r z) d.π :=
    pairRoute_integrable (χ := d.π) (g := fun x => Exterior.oldClip d x)
      (Ξ := fun z => w.f.atPair z)
      d.D d.ht.1 d.Q Exterior.a Exterior.b hC hgb hgm w.f.i w.f.j hR hat
  have hRouteB : Integrable (fun z => Exterior.route d w.f w.r (w.l z, z.2)) d.π :=
    pairRoute_integrable (χ := d.π) (g := fun x => Exterior.oldClip d x)
      (Ξ := fun z => w.f.atPair (w.l z, z.2))
      d.D d.ht.1 d.Q Exterior.a Exterior.b hC hgb hgm w.f.i w.f.j hR hatb
  have hRise : Integrable
      (fun z => Exterior.route d w.f w.r z - Exterior.route d w.f w.r (w.l z, z.2)) d.π :=
    hRoute.sub hRouteB
  have hErr : Integrable (w.error d) d.π := by
    refine (hRise.sub hShift).congr (Filter.Eventually.of_forall fun z => ?_)
    have h := route_pointwise d w (w.l z) z
    simp only [Pi.sub_apply, Exterior.Job.error, Exterior.Job.shift, Exterior.residual,
      Exterior.movement, Exterior.bottom]
    linarith
  refine ⟨hShift, hErr, ?_⟩
  funext z
  exact route_pointwise d w (w.l z) z

end
end SKSharp.Long.Proofs
