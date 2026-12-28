module
public import SX.Short.Statements.PrimitiveExpansion
public import HeatCubicEndpointFamily
public import HeatCubicTrialFamily
public import HeatShiftPanelClip
public import PlacementWeight
public import PlacementFlatten
public import HeatCompactChooseMeasure
public import HeatCompactBound
public import SitesObserve
public import SitesScalar
public import HeatCubicSitePayoff

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites

section Helpers

variable {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}

private theorem clip_two_bound {b x : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    |SKUpper.clip b x| ≤ 2 := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) ((min_le_left _ _).trans hb2)⟩

private theorem feature_abs (o : SKSharp.Primitive.Order r) :
    ∀ z, |SKSharp.Primitive.feature o z| ≤ 1 :=
  fun z => le_of_eq (pair_abs _ _ z)

private theorem factor_bounded {X : Type} {w : SKSharp.Heat.CompactWeights} {A M : ℝ}
    (hw : w.Bounded A M) {a : SKSharp.Heat.ClockLevel} {l : List (X × SKSharp.Heat.ClockLevel)}
    {T : SKSharp.Heat.CompactTree X} {R : SKSharp.Heat.Placement.Route X}
    (hR : R ∈ SKSharp.Heat.Placement.routes a l T) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ σ : SKSharp.Heat.Placement.Times, ‖R.factor w σ‖ ≤ W := by
  have hA : 0 ≤ A := hw.b_nonneg
  have hK : (0:ℝ) ≤ ((T.size + 2 * l.length : ℕ) : ℝ) := Nat.cast_nonneg _
  have hW : 0 ≤ (1 + (1 + ((T.size + 2 * l.length : ℕ) : ℝ)) * A) ^ l.length := by
    apply pow_nonneg
    have := mul_nonneg (add_nonneg zero_le_one hK) hA
    linarith
  refine ⟨_, hW, fun σ => ?_⟩
  rw [SKSharp.Heat.Placement.Route.factor_eq]
  split_ifs
  · exact SKSharp.Heat.Placement.route_coeff_bound hw hR σ
  · rw [norm_zero]
    exact hW

private theorem read_bound (T : SKSharp.Primitive.Template o) (R : SKSharp.Primitive.RouteOn o)
    (hR : R ∈ T.activeRoutes) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (G : SKSharp.Primitive.test o), (∀ y, |G y| ≤ o.C) →
      ∀ (x : SKSharp.Primitive.oldTimes o) (σ : SKSharp.Heat.Placement.Times),
        ‖T.read R x G σ‖ ≤ B := by
  have : IsFiniteMeasure (freeMeasure r.D) := by
    unfold freeMeasure
    infer_instance
  have hR' : R ∈ SKSharp.Heat.Placement.routes 0 T.L T.tree := List.mem_of_mem_filter hR
  obtain ⟨W, hW0, hW⟩ :=
    factor_bounded (CompactWeights.ofFree_bounded r.D.s (freeMeasure r.D)) hR'
  have hK0 : 0 ≤ cumulantBound (SKSharp.Primitive.marksA o) *
      (o.C * (2:ℝ) ^ (SKSharp.Primitive.marksA o).card) :=
    mul_nonneg (by unfold cumulantBound; positivity) (mul_nonneg o.nonneg (by positivity))
  refine ⟨W * (cumulantBound (SKSharp.Primitive.marksA o) *
      (o.C * (2:ℝ) ^ (SKSharp.Primitive.marksA o).card)), mul_nonneg hW0 hK0,
    fun G hG x σ => ?_⟩
  have hf := endpointCubicTest_bound r.D r.ht.1 r.Q (SKUpper.clip o.b) (B := 2) (C := o.C)
    zero_le_two o.nonneg (fun y _ => clip_two_bound o.pos.le o.cap) G hG
    (SKSharp.Primitive.feature o) (feature_abs o) (SKSharp.Primitive.marksA o)
    (R.tree.retimeClocks (T.atTime x σ))
  unfold SKSharp.Primitive.Template.read
  rw [SKSharp.Heat.Placement.Route.panel, norm_mul]
  exact mul_le_mul (hW _) hf (norm_nonneg _) hW0

set_option maxHeartbeats 1000000 in
private theorem read_measurable {Z : Type} [MeasurableSpace Z]
    (T : SKSharp.Primitive.Template o) (R : SKSharp.Primitive.RouteOn o)
    (Ξ : Z → SKSharp.Primitive.oldTimes o) (hΞ : Measurable Ξ)
    (G : Z → SKSharp.Primitive.test o) (hG : ∀ y, Measurable fun z => G z y) :
    Measurable (fun p : Z × SKSharp.Heat.Placement.Times => T.read R (Ξ p.1) (G p.1) p.2) := by
  have : IsFiniteMeasure (freeMeasure r.D) := by
    unfold freeMeasure
    infer_instance
  have hc : Continuous (SKUpper.clip o.b) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hF := endpointCubicTest_measurable r.D r.ht.1 r.Q (SKUpper.clip o.b) hc.measurable
    G hG (SKSharp.Primitive.feature o) (feature_abs o) (SKSharp.Primitive.marksA o)
  have hP : Measurable (fun p : Z × SKSharp.Heat.Placement.Times =>
      R.panel r.w (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) (G p.1)
        (SKSharp.Primitive.feature o) (SKSharp.Primitive.marksA o)) p.2) :=
    SKSharp.Heat.Placement.Route.panel_family_measurable
      (SKSharp.Heat.CompactWeights.ofFree_left_measurable r.D.s (freeMeasure r.D))
      (SKSharp.Heat.CompactWeights.ofFree_right_measurable r.D.s (freeMeasure r.D)) _ hF R
  have hr : Measurable (fun p : Z × SKSharp.Heat.Placement.Times =>
      SKSharp.Heat.Placement.rootPanelAt 0 T.tree (T.lift (Ξ p.1)) p.2) :=
    SKSharp.Heat.Placement.rootPanelAt_general_measurable 0 T.tree
      (fun z => T.lift (Ξ z)) (T.mlift.comp hΞ)
  have hpair : Measurable (fun p : Z × SKSharp.Heat.Placement.Times =>
      (p.1, SKSharp.Heat.Placement.rootPanelAt 0 T.tree (T.lift (Ξ p.1)) p.2)) :=
    measurable_fst.prodMk hr
  have hcomp := hP.comp hpair
  unfold SKSharp.Primitive.Template.read
  exact hcomp

end Helpers

set_option maxHeartbeats 1000000 in
public theorem PrimitivePanelRegular : SKSharp.Primitive.PanelRegularStatement := by
  unfold SKSharp.Primitive.PanelRegularStatement SKSharp.Primitive.PanelRegular
  intro β r o T R hR
  obtain ⟨B, hB0, hB⟩ := read_bound T R hR
  refine ⟨?_, ?_⟩
  · intro G hG
    refine ⟨B, hB0, fun x => ⟨?_, fun σ => hB G hG x σ⟩⟩
    have hm : Measurable (fun p : Unit × SKSharp.Heat.Placement.Times =>
        T.read R ((fun _ : Unit => x) p.1) ((fun _ : Unit => G) p.1) p.2) :=
      read_measurable (Z := Unit) T R (fun _ => x) measurable_const (fun _ => G)
        (fun _ => measurable_const)
    have hf : Measurable (fun σ : SKSharp.Heat.Placement.Times => ((), σ)) :=
      measurable_const.prodMk measurable_id
    have hcomp := hm.comp hf
    exact hcomp
  · intro Z _ d hd
    unfold SKSharp.Primitive.Family.Strict at hd
    have hO : Measurable (fun z : Z => d.other z) := (measurable_fst.comp d.mx).prodMk d.mt
    have h1 := read_measurable T R (fun z => d.other z) hO d.G d.mG
    have h2 := read_measurable T R d.x d.mx d.G d.mG
    refine ⟨?_, B + B, add_nonneg hB0 hB0, fun z σ => ?_⟩
    · have key : Measurable (fun p : Z × SKSharp.Heat.Placement.Times => T.moved d R p.1 p.2) :=
        h1.sub h2
      exact key
    · have hGz : ∀ y, |d.G z y| ≤ o.C := fun y => (hd.2 z).2 y
      exact (norm_sub_le _ _).trans (add_le_add (hB _ hGz _ _) (hB _ hGz _ _))

end SKSharp.Short.Proofs
