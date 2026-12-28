module
public import SX.Lower.Statements.Growth

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical Topology

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites LowerFork

theorem growthSingles_of_frames : GrowthSinglesStatement := by
  intro norm P g A p C X geo frames budgets dom costs s hs e i
  let _ : IsFiniteMeasure X.χ := geo.finite
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
  have hν := (norm X.D _ hn hN X.ht X.hc X.mass).2.2.1
  obtain ⟨B, hB⟩ := budgets.choose s hs
  obtain ⟨W, hW, hC⟩ := costs s hs B hB
  have hF := (frames s hs e).1
  have hv : 0 < BudgetScale.threshold X.n :=
    Real.rpow_pos_of_pos (radius_pos (by omega)) _
  have hM : 0 ≤ growthMoment g s := by unfold growthMoment; positivity
  refine (frame_sum X.D hn hN X.ht X.hc hν hF i none some B (X.atSize (X.n - 1) s)
    (Sides.price_pos (depth s) p).le (dom s hs B hB) (W := W) ?_).enlarge hC
  intro l
  exact (frame_price X.D hn hN X.ht X.hc hν hF i (some l) hv (hB.positive l)
    hM (hB.valid l) (hB.high l) (hB.eligible e l)).enlarge (hW l)

private theorem growth_cost {P : Parameters} {X : Sample P} {g a b c : ℕ}
    (geo : X.Geo g) (site : X.GrowthSiteBound a) (single : X.GrowthSingles b)
    (out : X.GrowthReadout c) :
    X.Absolute X.rest (c + (1 + ((1 + 1 + b) + a))) := by
  intro s hs e
  let _ : IsFiniteMeasure X.χ := geo.finite
  have hn : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn
  have hpow : X.r^4 ≤ X.r^3 :=
    pow_le_pow_of_le_one hr.le (radius_le hn) (by decide)
  have h₁ : Moving.Majorant X.χ (X.growthSite s e) (Sides.price (depth s) a * X.r^3) := by
    have hpos := (Sides.price_pos (depth s) a).le
    have hnonneg := mul_nonneg hpos (pow_nonneg hr.le 3)
    refine ⟨_, integrable_const (Sides.price (depth s) a * X.r^3), ?_, ?_⟩
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hnonneg geo.mass_le
    filter_upwards [site s hs e] with x hx
    exact ⟨hnonneg, hx.trans (mul_le_mul_of_nonneg_left hpow hpos)⟩
  have h₂ := Moving.Majorant.finsetPrice (Finset.range 4) (X.growthSingle s e)
    (fun i _ => single s hs e i)
  obtain ⟨hint, hbound⟩ := out s hs e
  have h₃ := ((h₂.add h₁).scale (Sides.price_pos (depth s) c).le).mono
    (G := fun x => |X.rest s e x|) hbound
  refine ⟨hint, (h₃.bound (.of_forall fun _ => abs_nonneg _)).trans ?_⟩
  have h := ((Sides.Small.paid (depth s) c).mul
    ((((Sides.Small.two (depth s)).mul (Sides.Small.two (depth s))).mul
      (Sides.Small.paid (depth s) b)).add (Sides.Small.paid (depth s) a))).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le 3))
  rw [Finset.card_range]
  push_cast
  exact le_of_eq (by ring)

theorem restoration_of_parts (h : Inputs)
    (frames : GrowthFramesStatement) (poly : GrowthPolynomialStatement)
    (site : GrowthSiteStatement) (budgets : GrowthBudgetsStatement)
    (dom : GrowthDominationStatement) (bills : GrowthBillsStatement)
    (costs : GrowthFrameCostsStatement) (readout : GrowthReadoutStatement) :
    RestorationStatement := by
  intro P
  obtain ⟨g, hg⟩ := h.geo P
  obtain ⟨p, hp⟩ := poly g
  obtain ⟨a, ha⟩ := site h.shared.errors.2.1 P g p
  obtain ⟨A, hA⟩ := budgets P g
  obtain ⟨B, hB⟩ := bills P g A
  obtain ⟨b, hb⟩ := costs g A p B
  obtain ⟨c, hc⟩ := readout h.shared.norm.1 h.shared.expand.2.2.2.1
    h.shared.expand.2.2.2.2 h.shared.errors.1 P
  refine ⟨c + (1 + ((1 + 1 + b) + a)), ?_⟩
  filter_upwards [hg, h.charts P, hA] with z hgeo hcharts hbudgets
  filter_upwards [hgeo, hcharts, hbudgets] with n hX hY hZ
  intro X hz hn
  have geo := hX X hz hn
  have charts := hY X hz hn
  have budget := hZ X hz hn geo charts
  have frame := frames h.shared.norm.1 h.shared.expand.2.2.2.1 P g X geo charts
  have polynomial := hp P X charts frame
  have charges := growthSingles_of_frames h.shared.norm.1 P g A p b X geo frame budget
    (dom h.shared.norm.1 P g A p X charts polynomial)
    (hb P X geo (hB X geo budget))
  exact growth_cost geo (ha X geo charts frame polynomial budget.small)
    charges (hc g X geo charts)

private theorem growth_paid {P : Parameters} {X : Sample P} {g : ℕ}
    (geo : X.Geo g) {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ContinuousOn f X.region) (hb : ∀ x ∈ X.region, |f x| ≤ K) :
    History.Paid X.t X.L X.S f K := by
  let _ : IsFiniteMeasure X.χ := geo.finite
  have hm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  have hi : IntegrableOn f X.region := by
    apply Integrable.of_bound (μ := X.χ) (hf.aestronglyMeasurable hm) K
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (Real.norm_eq_abs _).trans_le (hb x hx)
  have hsub (i : Fin X.m) (h : i ∈ X.S) : X.cell i ⊆ X.region :=
    subset_iUnion_of_subset i (subset_iUnion_of_subset h (Subset.refl _))
  refine ⟨fun i h => hi.mono_set (hsub i h), ?_⟩
  have hL := geo.tiling.length
  have hcell (i : Fin X.m) (h : i ∈ X.S) : cellAbs (X.t i) X.L f ≤ X.L*K := by
    rw [cellAbs, intervalIntegral.integral_of_le (le_add_of_nonneg_right hL.le)]
    have h₁ : IntegrableOn (fun _ : ℝ => K) (X.cell i) :=
      (integrable_const (μ := X.χ) K).mono_measure (Measure.restrict_mono (hsub i h) le_rfl)
    refine (integral_mono_ae (hi.mono_set (hsub i h)).abs h₁ ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (show MeasurableSet (X.cell i) from measurableSet_Ioc)]
        with x hx
      exact hb x (hsub i h hx)
    rw [Sample.cell, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
      (le_add_of_nonneg_right hL.le), add_sub_cancel_left]
  have hcard : X.S.card ≤ X.m := by simpa using Finset.card_le_univ X.S
  have hmL : (X.S.card:ℝ) * X.L ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hL.le).trans geo.tiling.total
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hK hmL

private theorem growth_slope {P : Parameters} {X : Sample P} {g C : ℕ}
    (geo : X.Geo g) (bound : X.GrowthInterior C) (limits : X.GrowthLimits)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) :
    History.Paid X.t X.L X.S (X.slope s e) (Sides.price s.length C) := by
  obtain ⟨hcont, hlim⟩ := limits s hs e
  refine growth_paid geo (Sides.price_pos _ _).le hcont ?_
  intro x hx
  obtain ⟨hlt, ht⟩ := hlim x hx
  have : (𝓝[>] (X.mark s e x)).NeBot := nhdsWithin_Ioi_neBot' ⟨_, hlt⟩ le_rfl
  apply le_of_tendsto ht.abs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
    with v hv hv'
  exact bound s hs e x hx v ⟨hv, le_of_lt hv'⟩

theorem terminal_of_parts (h : Inputs) (continuation : GrowthContinuationStatement)
    (interior : GrowthInteriorStatement) (limits : GrowthLimitsStatement) : TerminalStatement := by
  intro P
  obtain ⟨g, hg⟩ := h.geo P
  obtain ⟨m, hm⟩ := h.moments P
  obtain ⟨C, hc⟩ := interior h.shared.norm.1 P m
  refine ⟨C, ?_⟩
  filter_upwards [hg, h.charts P, hm] with z hgeo hcharts hmoments
  filter_upwards [hgeo, hcharts, hmoments] with n hX hY hZ
  intro X hz hn s hs
  have charts := hY X hz hn
  have geo := hX X hz hn
  have cont := continuation h.shared.expand.2.2.2.1 h.shared.expand.2.2.1
    P g m X geo charts (hZ X hz hn)
  have pay := growth_slope geo (hc X cont)
    (limits h.shared.move.1 h.shared.move.2.2.2 P X charts)
  cases s with
  | nil => exact pay [] hs false
  | cons e s =>
    have hlen : (s ++ [false]).length = (e::s).length := by simp
    simpa only [Sample.Z, hlen] using pay (s ++ [false]) (hlen.trans_le hs) e

end
end SKSharp.Low
