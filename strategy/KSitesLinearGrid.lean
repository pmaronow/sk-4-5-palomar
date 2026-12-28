module
public import WeakClock
public import KSitesLinearAlong
public import KMovingIntervalFTC

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]

structure LinearSpineGeometry (S : Spine (Name O)) (a b : O) (p₀ p₁ : ClockLevel) : Prop where
  lower_pos : 0<p₀
  interval : p₀<p₁
  upper_lt_one : p₁<1
  fixed_clocks : S.avoidsWindow (Icc p₀ p₁)
  ordered : (S.pairChart (.inl a) (.inl b) p₀).orderedForks
  before : Before 0 (S.pairChart (.inl a) (.inl b) p₀)
  reduced : (S.pairChart (.inl a) (.inl b) p₀).Reduced
  labels : (S.pairChart (.inl a) (.inl b) p₀).labels=(active ∅).val

variable {S : Spine (Name O)} {a b : O} {p₀ p₁ : ClockLevel}

theorem LinearSpineGeometry.at_least (geo : LinearSpineGeometry S a b p₀ p₁) {q : ClockLevel} (hq : p₀≤q) :
    (S.pairChart (.inl a) (.inl b) q).orderedForks ∧ Before 0 (S.pairChart (.inl a) (.inl b) q) ∧
      (S.pairChart (.inl a) (.inl b) q).Reduced ∧ (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val := by
  obtain ⟨hO,hB,hR⟩ := S.pairChart_at_least (.inl a) (.inl b) geo.lower_pos hq geo.ordered geo.before geo.reduced
  exact ⟨hO,hB,hR,(S.pairChart_labels (.inl a) (.inl b) q p₀).trans geo.labels⟩

theorem scalarLinearAlong_eq_off (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (l q u : ClockLevel) (hq : q∈Ioo l u)
    (hS : S.avoidsWindow (Ioo l u)) (geo : LinearSpineGeometry S a b p₀ p₁) (hql : p₀≤q)
    (hNoAtom : parisiFreeMeasure μ D.s {q}=0) :
    scalarLinearAlong D clock ht G a b i μ S q =
      scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) q) q := by
  let T := S.pairChart (.inl a) (.inl b) q
  have hT := geo.at_least hql
  have he := scalarLinearTie_eq_value_of_noAtom D clock ht G a b hab hG i μ hμ l q u hq hNoAtom
    S (S.excludesClock_of_avoidsWindow _ q hq hS) T rfl hT.1 hT.2.2.1 hT.2.2.2
    (S.windowForks_pairChart (.inl a) (.inl b) _ q hS hq)
  rw [scalarLinearAlong,kernelLevel_coe,scalarLinearOff_eq_full_sub_tie,he]

set_option maxHeartbeats 1800000 in
theorem hasDerivAt_scalarLinearAlong_cell (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i j : ℕ) (hij : i≠j)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (l q u : ClockLevel) (hq : q∈Ioo l u)
    (geo : LinearSpineGeometry S a b p₀ p₁) (hl : p₀≤l) (hu : u≤p₁)
    (hGap : parisiFreeMeasure μ D.s (Ioo l u)=0) :
    HasDerivAt (scalarLinearAlong D clock ht G a b i μ S)
      (scalarDerivativeAlong D clock ht G a b i j μ S q) (q:ℝ) := by
  let T := S.pairChart (.inl a) (.inl b) q
  let J := Ioo l u
  have hSub : J⊆Icc p₀ p₁ := fun z (hz : z∈Ioo l u) => ⟨hl.trans hz.1.le,hz.2.le.trans hu⟩
  have hS := S.avoidsWindow_mono hSub geo.fixed_clocks
  have hT := geo.at_least (hl.trans hq.1.le)
  have hW := S.windowForks_pairChart (.inl a) (.inl b) J q hS hq
  have hD := hasDerivAt_scalarLinearOff_nested D clock ht G a b hab hG i j hij μ hμ l q u hq hGap
    S (S.stemBefore_of_pairChart (.inl a) (.inl b) q hT.1) T rfl hT.1 hT.2.2.1 hT.2.2.2 hW
  rw [scalarLinearDerivativeNested_eq D clock ht G a b hG i j hij μ T hT.1 hT.2.2.2] at hD
  unfold scalarDerivativeAlong
  rw [kernelLevel_coe]
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show (q:ℝ)∈Ioo (l:ℝ) (u:ℝ) from hq)] with r hr
  let p := kernelLevel r
  have hr' : r∈Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
  have hp : (p:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hpJ : p∈J := by change (l:ℝ)<(p:ℝ) ∧ (p:ℝ)<u; rwa [hp]
  have hNoAtom := measure_mono_null (singleton_subset_iff.mpr hpJ) hGap
  have he := scalarLinearAlong_eq_off D clock ht G hab hG i μ hμ l p u hpJ hS geo (hl.trans hpJ.1.le) hNoAtom
  symm
  calc
    scalarLinearOff D clock ht G a b i μ (retimeWindow q r T) r =
        scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) p) (p:ℝ) := by
      rw [show retimeWindow q r T = S.pairChart (.inl a) (.inl b) p from
        S.retimeWindow_pairChart (.inl a) (.inl b) J q hS hq r,hp]
    _ = scalarLinearAlong D clock ht G a b i μ S r := hp ▸ he.symm

theorem continuousOn_scalarLinearAlong_grid (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (geo : LinearSpineGeometry S a b p₀ p₁) (N : Finset ClockLevel) (hp₀ : p₀∈N) (hp₁ : p₁∈N)
    (hN : ∀ᵐ r ∂parisiFreeMeasure μ D.s, r∈N) :
    ContinuousOn (scalarLinearAlong D clock ht G a b i μ S) (Icc (p₀:ℝ) p₁) := by
  let T := S.pairChart (.inl a) (.inl b)
  let f := scalarLinearTest D clock ht G a b i μ
  let ν := parisiFreeMeasure μ D.s
  have h := S.continuousOn_pairChart_gridRun (.inl a) (.inl b) ν D.s N hN p₀ p₁ hp₀ hp₁
    geo.lower_pos geo.interval geo.fixed_clocks geo.ordered geo.before geo.reduced (marks i) f
    (scalarLinearTest_ready D clock ht G a b i μ)
    (fun U => (continuous_scalarLinearTest_shape D clock ht G a b i U).comp
      (continuous_const.prodMk continuous_id))
  have he (r : ℝ) (hr : r∈Icc (p₀:ℝ) p₁) :
      scalarLinearFull D clock ht G a b i μ (T (kernelLevel r)) =
        (T (kernelLevel r)).run (.ofFree D.s ν) 0 (marks i) f := by
    have hr' : r∈Icc (0:ℝ) 1 := ⟨p₀.property.1.trans hr.1,hr.2.trans p₁.property.2⟩
    have hk : (kernelLevel r:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
    have hl : p₀≤kernelLevel r := by change (p₀:ℝ)≤(kernelLevel r:ℝ); rw [hk]; exact hr.1
    have hg := geo.at_least hl
    exact (T (kernelLevel r)).run_nativeScalar_eq_ofFree μ D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ hμ 0 (marks i) hg.1 hg.2.1 f
  exact (h.congr he).sub ((continuous_scalarLinearTieValue_chart D clock ht G i μ S geo.fixed_clocks
    (left_mem_Icc.mpr geo.interval.le)).continuousOn)

theorem hasDerivAt_scalarLinearAlong_grid (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i j : ℕ) (hij : i≠j)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (geo : LinearSpineGeometry S a b p₀ p₁)
    (N : Finset ClockLevel) (hp₀ : p₀∈N) (hp₁ : p₁∈N) (hN : ∀ᵐ r ∂parisiFreeMeasure μ D.s, r∈N)
    {r : ℝ} (hr : r∈Ioo (p₀:ℝ) p₁) (hrN : r∉N.image Subtype.val) :
    HasDerivAt (scalarLinearAlong D clock ht G a b i μ S)
      (scalarDerivativeAlong D clock ht G a b i j μ S r) r := by
  let q := kernelLevel r
  have hr' : r∈Icc (0:ℝ) 1 := ⟨p₀.property.1.trans hr.1.le,hr.2.le.trans p₁.property.2⟩
  have hq : (q:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hqI : q∈Ioo p₀ p₁ := by change (p₀:ℝ)<(q:ℝ) ∧ (q:ℝ)<p₁; rwa [hq]
  have hqN : q∉N := fun h => hrN (Finset.mem_image.mpr ⟨q,h,hq⟩)
  obtain ⟨l,u,hl,hu,hp,hGap⟩ := exists_open_grid_cell (parisiFreeMeasure μ D.s) N hN hp₀ hp₁ hqI hqN
  rw [←hq]
  exact hasDerivAt_scalarLinearAlong_cell D clock ht G hab hG i j hij μ hμ l q u hp geo hl hu hGap

end
end SKSharp.Heat.Sites
