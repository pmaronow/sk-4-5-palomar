module
public import SX.Lower.Statements.Mixed
public import SX.Lower.Assembly.Start

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.Low
noncomputable section
open LowerFork

private theorem mixed_cost {P : Parameters} {X : Sample P} {a b c g : ℕ}
    (geo : X.Geo a) (charts : X.Charts) (slope : X.MixSlope)
    (loc : X.MixLocal b) (limit : X.MixLimit g c) :
    X.Absolute X.mixed (c + (1 + (b + g))) := by
  intro s hs e
  let _ : IsFiniteMeasure X.χ := geo.finite
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  have hp : 0 ≤ X.mixReserve g := by unfold Sample.mixReserve; positivity
  have hconst : Moving.Majorant X.χ (fun _ => X.mixReserve g) (X.mixReserve g) := by
    refine ⟨_, integrable_const _, ?_, .of_forall fun _ => ⟨hp,le_rfl⟩⟩
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hp geo.mass_le
  have h := ((loc s hs e).add hconst).scale (Sides.price_pos (depth s) c).le
  have h' := h.mono (G := fun x => |X.mixed s e x|) (by
    filter_upwards [ae_restrict_mem (μ := volume)
      (retainedRegion_measurable X.D P.J X.t X.L X.r P.η)] with x hx
    exact limit s hs e x hx)
  have hm : AEStronglyMeasurable (X.mixed s e) X.χ :=
    (charts.regular s ((Nat.sub_le _ _).trans hs) 4 e).aestronglyMeasurable.sub
      (aestronglyMeasurable_const.mul (slope s hs e).1)
  constructor
  · obtain ⟨f,hf,_,hb⟩ := h'
    exact hf.mono' hm (hb.mono fun x hx => (Real.norm_eq_abs _).trans_le hx.2)
  refine (h'.bound (.of_forall fun _ => abs_nonneg _)).trans ?_
  have hg : Sides.Small (depth s) g ((2:ℝ)^g) :=
    ⟨by positivity, pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hc := ((Sides.Small.paid (depth s) c).mul ((Sides.Small.paid (depth s) b).add hg)).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le 3))
  unfold Sample.mixReserve
  exact le_of_eq (by ring)

theorem mixed_of_parts (h : Inputs)
    (slope : MixedSlopeStatement) (right : MixedRightStatement)
    (identity : MixedIdentityStatement) (panels : MixedPanelStatement)
    (count : MixedCountStatement) (fork : MixedForkStatement)
    (read : MixedReadStatement) (square : MixedSquareStatement)
    (reach : MixedReachStatement) (early : MixedEarlierStatement)
    (equal : MixedEqualStatement) (late : MixedLaterStatement)
    (select : MixedSelectStatement) (trim : MixedTrimStatement)
    (budget : MixedBudgetStatement) (loc : MixedLocalStatement)
    (path : MixedPathStatement) (point : MixedPointStatement)
    (inside : MixedInsideStatement) (outer : MixedPanelsStatement)
    (limit : MixedLimitStatement) : MixedStatement := by
  intro P
  have norm := h.shared.norm.1
  obtain ⟨a,ha⟩ := h.geo P
  obtain ⟨t,ht⟩ := h.thermal P
  obtain ⟨g,hg⟩ := budget P a
  obtain ⟨b,hb⟩ := loc t
  obtain ⟨u,hu⟩ := panels norm
  obtain ⟨k,hk⟩ := count norm
  obtain ⟨d,hd⟩ := inside norm u
  obtain ⟨c,hc⟩ := limit norm P k d
  refine ⟨c + (1 + (b + g)), Along.mono
    (Along.and ha (Along.and (h.charts P) (Along.and ht hg))) ?_⟩
  rintro X ⟨geo,charts,thermal,prepare⟩
  have funds := prepare geo charts
  have Z := slope norm h.shared.move.1 h.shared.move.2.2.2 P X charts
  have R := right norm P X charts
  have I := identity h.shared.move.2.1 h.shared.expand.2.2.2.1 P X charts Z R
  have U := hu P X charts
  have F := fork P u X charts U
  have A := read P u X charts U F
  have V := square h.shared.expand.2.2.1 P u X charts U F A
  have H := reach P u X charts U F A
  have pt := point P g X funds A V (early P u X charts U F A H)
    (equal P u X charts U F A H) (late P u X charts U A)
  have ins := hd P g X charts funds U pt (select P u X charts U A H)
    (trim P u X charts U A) (path P g X funds A V)
  have out := outer norm P g u d X charts U ins
  exact mixed_cost geo charts Z (hb P X charts thermal) (hc g X I R (hk P X charts) out)

end
end SKSharp.Low
