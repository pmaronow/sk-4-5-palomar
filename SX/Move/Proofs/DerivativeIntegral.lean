module
public import SX.Move.Statements.Strict

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Scalar

private theorem retime_before_order {X : Type} (D : Trial) (hc : WeakClock D)
    (T : CompactTree X) (hO : T.orderedForks) (hB : Before 0 T) :
    (T.retimeClocks (trialClockEquiv D hc).symm).orderedForks ∧
      Before 0 (T.retimeClocks (trialClockEquiv D hc).symm) := by
  have hφ := trialClockEquiv_symm_strictMono D hc
  have h0 : (trialClockEquiv D hc).symm (0 : ClockLevel) = 0 := by
    apply (trialClockEquiv D hc).injective
    rw [Homeomorph.apply_symm_apply, trialClockEquiv_eq D hc]
    exact ((CompactRow.trialVarianceClock_properties D hc).2.2.1).symm
  refine ⟨CompactTree.ordered_retime hφ T hO, ?_⟩
  have h := Sites.Before.retime hφ hB
  rw [h0] at h
  exact h

private theorem integrand_eq {P : Type} [Fintype P] (D : Trial) (n : ℕ) (hn : 0 < n)
    (hN : D.N = n + 1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hmass : VarianceClockMassTransport D)
    (G : (P → Configuration D.N) → ℝ) (a b : P) (hab : a ≠ b)
    (S : Spine (Name P)) (i l : ℕ) (hil : i ≠ l) (z : ClockLevel)
    (hO : (S.pairChart (.inl a) (.inl b) z).orderedForks)
    (hB : Before 0 (S.pairChart (.inl a) (.inl b) z))
    (hL : (S.pairChart (.inl a) (.inl b) z).labels = (active ∅).val) :
    linearResponseSecond D ht.1 (CompactRow.ofTrial D hn ht hc) G a b
        (physicalPairChart D hc S a b z) i l ((trialClockEquiv D hc).symm z) =
      scalarLinearDerivative D hc ht.1 G a b i l (imageProfile D)
        (S.pairChart (.inl a) (.inl b) z) z := by
  obtain ⟨hO', hB'⟩ := retime_before_order D hc _ hO hB
  have hL' : (physicalPairChart D hc S a b z).labels = (active ∅).val := by
    unfold physicalPairChart
    rw [CompactTree.retime_labels]
    exact hL
  have key := linearResponseSecond_eq_scalarLinearDerivative D hn hN ht hc hmass G a b hab i l hil
    (physicalPairChart D hc S a b z) hO' hB' hL' ((trialClockEquiv D hc).symm z)
  rw [physicalPairChart_warp, varianceMap_trialClockEquiv_symm] at key
  exact key

public theorem DerivativeIntegral : SKSharp.MoveDerivativeIntegralStatement := by
  unfold SKSharp.MoveDerivativeIntegralStatement
  intro D n hn hN ht hc hmass P _ G a b hab S p q hpq hq1 hS hV i l hil Q ψ
  have hle : (p:ℝ) ≤ (q:ℝ) := Subtype.coe_le_coe.mpr hpq.le
  have hqmem : q ∈ Ioo p 1 := ⟨hpq, hq1⟩
  obtain ⟨C, -, hCb⟩ := scalarDerivativeAlong_uniform D hc ht.1 G a b i l S hS hqmem
  have hmeas := measurable_scalarDerivativeAlong D hc ht.1 G a b i l (imageProfile D) S hS hqmem
  have hint : IntegrableOn (scalarDerivativeAlong D hc ht.1 G a b i l (imageProfile D) S)
      (Ioc (p:ℝ) (q:ℝ)) :=
    IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable C
      (.of_forall fun s => hCb (imageProfile D) s)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine hint.congr_fun (fun s hs => ?_) measurableSet_Ioc
  have hz : ((kernelLevel s : ClockLevel) : ℝ) = s := by
    have hrI : s ∈ Icc (0:ℝ) 1 := ⟨le_trans p.property.1 hs.1.le, le_trans hs.2 q.property.2⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hrI)
  have hmem : kernelLevel s ∈ Ioc p q :=
    ⟨Subtype.coe_lt_coe.mp (by rw [hz]; exact hs.1),
      Subtype.coe_le_coe.mp (by rw [hz]; exact hs.2)⟩
  obtain ⟨hO, hB, -, hL⟩ := hV (kernelLevel s) hmem
  exact (integrand_eq D n hn hN ht hc hmass G a b hab S i l hil (kernelLevel s) hO hB hL).symm

end SKSharp.Move.Proofs
