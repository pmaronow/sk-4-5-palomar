module
public import WeakClock
public import KSitesLinearGrid
public import HeatGridApprox
public import QuantitativeFollowup.FollowupCavityNativeSixStreamingApproximation

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]
variable {S : Spine (Name O)} {a b : O} {p₀ p₁ : ClockLevel}

set_option maxHeartbeats 2800000 in
theorem scalarLinearAlong_integrated (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i j : ℕ) (hij : i≠j)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ q, parisiFreeMeasure μ D.s {q}=0) (geo : LinearSpineGeometry S a b p₀ p₁) :
    (∫ r in (p₀:ℝ)..(p₁:ℝ), scalarDerivativeAlong D clock ht G a b i j μ S r) =
      scalarLinearAlong D clock ht G a b i μ S p₁ - scalarLinearAlong D clock ht G a b i μ S p₀ := by
  let B : Finset ClockLevel := {0,1,p₀,p₁}
  have hB₀ : (0:ClockLevel)∈B := by simp [B]
  have hB₁ : (1:ClockLevel)∈B := by simp [B]
  have hBp₀ : p₀∈B := by simp [B]
  have hBp₁ : p₁∈B := by simp [B]
  have hs : D.s∈Ioc (0:ℝ) 1 := ⟨D.floorRange.1,D.floorRange.2.trans (by norm_num)⟩
  have hs' : D.s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  let ν := parisiFreeMeasure μ D.s
  let W := GridLaw.preserving μ D.s hs hμ (hν 0) (hν 1) B hB₀ hB₁
  let μk := fun k => (W k).profile
  let round := preservingRound B
  let N := fun k => (W k).nodes
  have hp₀ (k : ℕ) : p₀∈N k := GridLaw.mem_preservingNodes B hB₀ hB₁ k hBp₀
  have hp₁ (k : ℕ) : p₁∈N k := GridLaw.mem_preservingNodes B hB₀ hB₁ k hBp₁
  have hΜ : Tendsto μk atTop (𝓝 μ) := tendsto_preservingMeasure μ B
  have hfloor (k : ℕ) : μk k∈scalarFloor D.s :=
    nativeStreaming_preserving_floor μ B hB₀ D.s hμ k
  have hMap (k : ℕ) : ν.map (round k)=parisiFreeMeasure (μk k) D.s :=
    nativeStreaming_free_preserving_map μ B hB₀ D.s hs' hμ k
  have hN (k : ℕ) : ∀ᵐ q ∂parisiFreeMeasure (μk k) D.s, q∈N k := by
    rw [← hMap k]
    exact (W k).ae_nodes
  let F (μ : Paper.ParisiMeasure) := scalarLinearAlong D clock ht G a b i μ S
  let U (μ : Paper.ParisiMeasure) := scalarDerivativeAlong D clock ht G a b i j μ S
  let T := S.pairChart (.inl a) (.inl b)
  obtain ⟨C,_,hC⟩ := scalarDerivativeAlong_uniform D clock ht G a b i j S geo.fixed_clocks
    (left_mem_Icc.mpr geo.interval.le)
  have hU (k : ℕ) : IntervalIntegrable (U (μk k)) volume (p₀:ℝ) p₁ := by
    have hm := measurable_scalarDerivativeAlong D clock ht G a b i j (μk k) S geo.fixed_clocks
      (left_mem_Icc.mpr geo.interval.le)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show (p₀:ℝ)≤p₁ from geo.interval.le)]
    exact IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable C (.of_forall (hC (μk k)))
  have hEnd (q : ClockLevel) (hq : q∈Icc p₀ p₁) :
      Tendsto (fun k => F (μk k) q) atTop (𝓝 (F μ q)) := by
    have hg := geo.at_least hq.1
    obtain ⟨B,hB₀,hB⟩ := scalarLinearTest_uniform D clock ht G a b i
    have h := (T q).run_nativeScalar_clockGates_converge μk μ hΜ D.s hs' hμ hfloor hν round
      (measurable_preservingRound _) (tendsto_preservingRound _) hMap 0 q (geo.lower_pos.trans_le hq.1)
      (hq.2.trans_lt geo.upper_lt_one) (marks i) [] hg.1 hg.2.1
      (scalarLinearTest D clock ht G a b i) (continuous_scalarLinearTest_shape D clock ht G a b i) B hB₀ hB
    have hh := scalarLinearTieValue_tendsto_profile D clock ht G i S q μk μ hΜ
    simpa only [F,scalarLinearAlong,kernelLevel_coe,clockGateProduct,List.map_nil,List.prod_nil,
      one_mul,scalarLinearTest,scalarLinearFull,T] using h.sub hh
  have hUlim (q : ClockLevel) (hq : q∈Icc p₀ p₁) :
      Tendsto (fun k => U (μk k) q) atTop (𝓝 (U μ q)) := by
    have hg := geo.at_least hq.1
    obtain ⟨B,hB₀,hB⟩ := scalarLinearDerivativeTest_uniform D clock ht G a b i j
    have h := (T q).run_nativeScalar_clockGates_converge μk μ hΜ D.s hs' hμ hfloor hν round
      (measurable_preservingRound _) (tendsto_preservingRound _) hMap 0 q (geo.lower_pos.trans_le hq.1)
      (hq.2.trans_lt geo.upper_lt_one) (marks i ++ marks j)
      [(mark i false,mark i true,false),(mark j false,mark j true,true)] hg.1 hg.2.1
      (scalarLinearDerivativeTest D clock ht G a b i j) (continuous_scalarLinearDerivativeTest_shape D clock ht G a b i j)
      B hB₀ hB
    simpa only [U,scalarDerivativeAlong,scalarLinearDerivative,kernelLevel_coe,T,scalarLinearDerivativeTest] using
      h.const_mul (siteScalarBeta D^2/2)
  refine intervalIntegral_eq_sub_grid_limit (show (p₀:ℝ)≤p₁ from geo.interval.le) (fun k => F (μk k))
    (fun k => U (μk k)) (fun k => (N k).image Subtype.val) (F μ) (U μ)
    (fun k => continuousOn_scalarLinearAlong_grid D clock ht G i (μk k) (hfloor k) geo (N k) (hp₀ k) (hp₁ k) (hN k))
    hU (fun k r hr hNr => hasDerivAt_scalarLinearAlong_grid D clock ht G hab hG i j hij (μk k) (hfloor k)
      geo (N k) (hp₀ k) (hp₁ k) (hN k) hr hNr)
    (hEnd p₀ (left_mem_Icc.mpr geo.interval.le)) (hEnd p₁ (right_mem_Icc.mpr geo.interval.le))
    (fun k => .of_forall (hC (μk k))) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (p₀:ℝ)) (b := (p₁:ℝ)))] with r hr
  let q := kernelLevel r
  have hr' : r∈Icc (0:ℝ) 1 := ⟨p₀.property.1.trans hr.1.le,hr.2.trans p₁.property.2⟩
  have hq : (q:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hqI : q∈Icc p₀ p₁ := by
    change (p₀:ℝ)≤(q:ℝ) ∧ (q:ℝ)≤p₁
    rw [hq]
    exact ⟨hr.1.le,hr.2⟩
  rw [←hq]
  exact hUlim q hqI

theorem scalarLinearOff_integrated (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i j : ℕ) (hij : i≠j)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ q, parisiFreeMeasure μ D.s {q}=0) (geo : LinearSpineGeometry S a b p₀ p₁)
    (l u : ClockLevel) (hl : l<p₀) (hu : p₁<u) (hS : S.avoidsWindow (Ioo l u)) :
    (∫ r in (p₀:ℝ)..(p₁:ℝ), scalarDerivativeAlong D clock ht G a b i j μ S r) =
      scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) p₁) p₁ -
      scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) p₀) p₀ := by
  rw [scalarLinearAlong_integrated D clock ht G hab hG i j hij μ hμ hν geo,
    scalarLinearAlong_eq_off D clock ht G hab hG i μ hμ l p₁ u ⟨hl.trans geo.interval,hu⟩ hS geo
      geo.interval.le (hν p₁),
    scalarLinearAlong_eq_off D clock ht G hab hG i μ hμ l p₀ u ⟨hl,geo.interval.trans hu⟩ hS geo le_rfl (hν p₀)]

end
end SKSharp.Heat.Sites
