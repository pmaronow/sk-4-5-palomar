module
public import WeakClock
public import KSitesLinearIntegrated
public import KPairChartAtomless

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]

def scalarLinearRightExtension (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (r : ℝ) : ℝ :=
  (S.pairChart (.inl a) (.inl b) (kernelLevel r)).run (.ofFree D.s (parisiFreeMeasure μ D.s)) 0 (marks i)
    (scalarLinearTest D clock ht G a b i μ) - scalarLinearTieValue D clock ht G i μ S (kernelLevel r)

theorem continuous_scalarLinearRightExtension (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (hν : ∀ q, parisiFreeMeasure μ D.s {q}=0)
    (S : Spine (Name O)) {J : Set ClockLevel} {q : ClockLevel} (hS : S.avoidsWindow J) (hq : q∈J) :
    Continuous (scalarLinearRightExtension D clock ht G a b i μ S) := by
  obtain ⟨C,hC,hB⟩ := scalarLinearTest_uniform D clock ht G a b i
  have h := S.continuous_pairChart_run_of_atomless (parisiFreeMeasure μ D.s) hν D.s 0 (.inl a) (.inl b) (marks i)
    (scalarLinearTest D clock ht G a b i μ) hS hq
    (fun U => (continuous_scalarLinearTest_shape D clock ht G a b i U).comp (continuous_const.prodMk continuous_id))
    C hC (hB μ)
  exact h.sub (continuous_scalarLinearTieValue_chart D clock ht G i μ S hS hq)

omit [Fintype O] in
theorem scalarLinearRightExtension_eq_along (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (S : Spine (Name O)) (q : ClockLevel)
    (hO : (S.pairChart (.inl a) (.inl b) q).orderedForks) (hB : Before 0 (S.pairChart (.inl a) (.inl b) q)) :
    scalarLinearRightExtension D clock ht G a b i μ S q = scalarLinearAlong D clock ht G a b i μ S q := by
  let T := S.pairChart (.inl a) (.inl b) q
  let f := scalarLinearTest D clock ht G a b i μ
  unfold scalarLinearRightExtension scalarLinearAlong
  simp only [kernelLevel_coe]
  change T.run (.ofFree D.s (parisiFreeMeasure μ D.s)) 0 (marks i) f - _ =
    T.run (nativeScalarWeights μ D.s) 0 (marks i) f - _
  rw [T.run_nativeScalar_eq_ofFree μ D.s ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ hμ 0
    (marks i) hO hB f]

theorem scalarLinearRightExtension_eq_off (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (S : Spine (Name O))
    (l q u : ClockLevel) (hq : q∈Ioo l u) (hS : S.avoidsWindow (Ioo l u))
    (hν : parisiFreeMeasure μ D.s {q}=0)
    (hO : (S.pairChart (.inl a) (.inl b) q).orderedForks)
    (hB : Before 0 (S.pairChart (.inl a) (.inl b) q))
    (hR : (S.pairChart (.inl a) (.inl b) q).Reduced)
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val) :
    scalarLinearRightExtension D clock ht G a b i μ S q =
      scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) q) q := by
  let T := S.pairChart (.inl a) (.inl b) q
  have he := scalarLinearTie_eq_value_of_noAtom D clock ht G a b hab hG i μ hμ l q u hq hν
    S (S.excludesClock_of_avoidsWindow _ q hq hS) T rfl hO hR hL
    (S.windowForks_pairChart (.inl a) (.inl b) _ q hS hq)
  rw [scalarLinearRightExtension_eq_along D clock ht G a b i μ hμ S q hO hB,scalarLinearAlong,
    kernelLevel_coe,scalarLinearOff_eq_full_sub_tie,he]

theorem scalarLinearOff_tendsto_right (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ q, parisiFreeMeasure μ D.s {q}=0) (S : Spine (Name O))
    (p u : ClockLevel) (hpu : p<u) (hS : S.avoidsWindow (Ioo p u))
    (hReady : ∀ q∈Ioo p u, let T := S.pairChart (.inl a) (.inl b) q
      T.orderedForks ∧ Before 0 T ∧ T.Reduced ∧ T.labels=(active ∅).val) :
    Tendsto (fun r => scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) (kernelLevel r)) r)
      (𝓝[>] (p:ℝ)) (𝓝 (scalarLinearRightExtension D clock ht G a b i μ S p)) := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_between hpu
  have h := (continuous_scalarLinearRightExtension D clock ht G a b i μ hν S hS ⟨hq₁,hq₂⟩).continuousAt
    (x := (p:ℝ))
  rw [← nhdsWithin_Ioo_eq_nhdsGT (show (p:ℝ)<u from hpu)]
  have hh : Tendsto (scalarLinearRightExtension D clock ht G a b i μ S)
      (𝓝[Ioo (p:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (scalarLinearRightExtension D clock ht G a b i μ S p)) :=
    h.continuousWithinAt
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let z := kernelLevel r
  have hr' : r∈Icc (0:ℝ) 1 := ⟨p.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
  have hz : (z:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hzJ : z∈Ioo p u := by change (p:ℝ)<(z:ℝ) ∧ (z:ℝ)<u; rwa [hz]
  have hT := hReady z hzJ
  simpa only [hz] using scalarLinearRightExtension_eq_off D clock ht G a b hab hG i μ hμ S p z u hzJ hS (hν z)
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2

end
end SKSharp.Heat.Sites
