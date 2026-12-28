module
public import WeakClock
public import KSitesLinearRight
public import KSitesPhysicalIntegrated

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]

set_option maxHeartbeats 2100000 in
theorem scalarLinearOff_integrated_fromRight (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i j : ℕ) (hij : i≠j) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ q, parisiFreeMeasure μ D.s {q}=0) (S : Spine (Name O))
    (p q u : ClockLevel) (hpq : p<q) (hqu : q<u) (hS : S.avoidsWindow (Ioo p u))
    (hReady : ∀ z∈Ioc p q, let T := S.pairChart (.inl a) (.inl b) z
      T.orderedForks ∧ Before 0 T ∧ T.Reduced ∧ T.labels=(active ∅).val) :
    (∫ r in (p:ℝ)..(q:ℝ), scalarDerivativeAlong D clock ht G a b i j μ S r) =
      scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) q) q -
      scalarLinearRightExtension D clock ht G a b i μ S p := by
  let T := S.pairChart (.inl a) (.inl b)
  let U := scalarDerivativeAlong D clock ht G a b i j μ S
  let A := scalarLinearRightExtension D clock ht G a b i μ S
  let B := scalarLinearOff D clock ht G a b i μ (T q) q
  let F (z : ℝ) := ∫ r in z..(q:ℝ), U r
  have hJ : q∈Ioo p u := ⟨hpq,hqu⟩
  obtain ⟨C,_,hC⟩ := scalarDerivativeAlong_uniform D clock ht G a b i j S hS hJ
  have hm := measurable_scalarDerivativeAlong D clock ht G a b i j μ S hS hJ
  have hUi (a b : ℝ) : IntervalIntegrable U volume a b := by
    exact ⟨IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable C (.of_forall (hC μ)),
      IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable C (.of_forall (hC μ))⟩
  have hF : Continuous F := by
    have h : F=-(fun z => ∫ r in (q:ℝ)..z,U r) := by
      funext z
      exact intervalIntegral.integral_symm (q:ℝ) z
    rw [h]
    exact (intervalIntegral.continuous_primitive hUi (q:ℝ)).neg
  have hA := continuous_scalarLinearRightExtension D clock ht G a b i μ hν S hS hJ
  have he (r : ℝ) (hr : r∈Ioo (p:ℝ) (q:ℝ)) : B-A r=F r := by
    let z := kernelLevel r
    have hrI : r∈Icc (0:ℝ) 1 := ⟨p.property.1.trans hr.1.le,hr.2.le.trans q.property.2⟩
    have hz : (z:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hrI)
    have hzI : z∈Ioo p q := by change (p:ℝ)<(z:ℝ) ∧ (z:ℝ)<q; rwa [hz]
    have hzJ : z∈Ioo p u := ⟨hzI.1,hzI.2.trans hqu⟩
    have hT := hReady z ⟨hzI.1,hzI.2.le⟩
    have hSub : Icc z q ⊆ Ioo p u := fun _ h => ⟨hzI.1.trans_le h.1,h.2.trans_lt hqu⟩
    have geo : LinearSpineGeometry S a b z q := ⟨bot_le.trans_lt hzI.1,hzI.2,hqu.trans_le u.property.2,
      S.avoidsWindow_mono hSub hS,hT.1,hT.2.1,hT.2.2.1,hT.2.2.2⟩
    have h := scalarLinearOff_integrated D clock ht G hab hG i j hij μ hμ hν geo p u hzI.1 hqu hS
    have hEq := scalarLinearRightExtension_eq_off D clock ht G a b hab hG i μ hμ S p z u hzJ hS (hν z)
      hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
    have hh : F z = B-A z := h.trans (congrArg (B-·) hEq.symm)
    simpa only [hz] using hh.symm
  let l := 𝓝[Ioo (p:ℝ) (q:ℝ)] (p:ℝ)
  let _ : l.NeBot := left_nhdsWithin_Ioo_neBot (show (p:ℝ)<q from hpq)
  have h₀ : Tendsto F l (𝓝 (F p)) := hF.continuousAt.continuousWithinAt
  have h₁ : Tendsto F l (𝓝 (B-A p)) := by
    have hLim : Tendsto A l (𝓝 (A p)) := hA.continuousAt.continuousWithinAt
    apply (tendsto_const_nhds.sub hLim).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact he r hr
  exact tendsto_nhds_unique h₀ h₁

variable {n : ℕ}

theorem linearResponseOff_integrated_fromRight (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i j : ℕ) (hij : i≠j) (S : Spine (Name O)) (p q u : ClockLevel) (hpq : p<q) (hqu : q<u)
    (hS : S.avoidsWindow (Ioo p u))
    (hReady : ∀ z∈Ioc p q, let T := S.pairChart (.inl a) (.inl b) z
      T.orderedForks ∧ Before 0 T ∧ T.Reduced ∧ T.labels=(active ∅).val) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let T := physicalPairChart D clock S a b
    let ψ := (trialClockEquiv D clock).symm
    (∫ r in (p:ℝ)..(q:ℝ), linearResponseSecond D hρ.1 Q G a b (T (kernelLevel r)) i j (ψ (kernelLevel r))) =
      linearResponseOff D hρ.1 Q G a b (T q) i (ψ q) -
        scalarLinearRightExtension D clock hρ.1 G a b i (imageProfile D) S p := by
  intro Q T ψ
  have hν (z : ClockLevel) : parisiFreeMeasure (imageProfile D) D.s {z}=0 := by
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 z
  have hGeo (z : ClockLevel) (hz : z∈Ioo p q) : LinearSpineGeometry S a b z q := by
    have hT := hReady z ⟨hz.1,hz.2.le⟩
    have hSub : Icc z q ⊆ Ioo p u := fun _ h => ⟨hz.1.trans_le h.1,h.2.trans_lt hqu⟩
    exact ⟨bot_le.trans_lt hz.1,hz.2,hqu.trans_le u.property.2,S.avoidsWindow_mono hSub hS,hT.1,hT.2.1,
      hT.2.2.1,hT.2.2.2⟩
  obtain ⟨z,hz₁,hz₂⟩ := exists_between hpq
  rw [linearResponseOff_chart D hn hN hρ clock mass G hab i (hGeo z ⟨hz₁,hz₂⟩) hz₂.le,
    ← scalarLinearOff_integrated_fromRight D clock hρ.1 G a b hab hG i j hij (imageProfile D) mass.2.1 hν
      S p q u hpq hqu hS hReady]
  apply intervalIntegral.integral_congr_Ioo_of_le (show (p:ℝ)≤q from hpq.le)
  intro r hr
  let z := kernelLevel r
  have hrI : r∈Icc (0:ℝ) 1 := ⟨p.property.1.trans hr.1.le,hr.2.le.trans q.property.2⟩
  have hz : (z:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hrI)
  have hzI : z∈Ioo p q := by change (p:ℝ)<(z:ℝ) ∧ (z:ℝ)<q; rwa [hz]
  simpa only [hz] using linearResponseSecond_chart D hn hN hρ clock mass G hab i j hij (hGeo z hzI) (le_refl z)

end
end SKSharp.Heat.Sites
