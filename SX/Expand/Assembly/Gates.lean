module
public import SX.Expand.Statements.Gates

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

theorem expSlots : ExpSlotsStatement := by
  intro X T xs
  obtain ⟨l,hx,hn,ho⟩ := exists_slots_outside (insert 0 (insert 1 T.forkNodes)) xs
  refine ⟨l,hx,⟨hn,fun z hz => ?_⟩,?_⟩
  · exact ⟨fun e => ho z hz (e.symm ▸ Finset.mem_insert_self _ _),
      fun h => ho z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  · intro h
    obtain ⟨z,hz,e⟩ := List.mem_map.mp h
    exact ho z hz (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem expMarkedContinuous (stamps : ExpStampedLimitStatement)
    (lim : ExpChargeLimitStatement) (bd : ExpChargeBoundStatement)
    (seq : ExpSequenceBoundStatement) : ExpMarkedContinuousStatement := by
  intro D ht hν m Q j A gs l T σ u hu hT hσ
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  refine continuous_iff_seqContinuous.mpr ?_
  intro z x hz
  have hclock (p : Level) : Tendsto (fun n => σ (z n).1 p) atTop (𝓝 (σ x.1 p)) :=
    (hσ p).continuousAt.tendsto.comp hz.fst_nhds
  obtain ⟨C,hC,hb,hb'⟩ := seq j D.N (fun n => (z n).2) x.2 hz.snd_nhds
  have hf n := bd D ht m Q j A (z n).2 C hC (hb n)
  have hg := bd D ht m Q j A x.2 C hC hb'
  exact stamps _ D.s (freeMeasure D) hν 0 u T l hu hT gs _ _ hclock
    (fun n => expCharge D ht Q A (z n).2) (expCharge D ht Q A x.2)
    (cumulantBound A * (C * 2^A.card)) (by unfold cumulantBound; positivity)
    (fun n => (hf n).1) hg.1 (fun n => (hf n).2) hg.2
    (lim D ht m Q j A _ _ hz.snd_nhds)

theorem expMarkedMatch (shape : expStrictShapeStatement) (bd : ExpChargeBoundStatement) :
    ExpMarkedMatchStatement := by
  intro D ht hν m Q j A gs l T σ u hu huT htop x hx h0 h1 hcur he huniq G
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := parisiFreeMeasure_finite D.profile.val D.s
  have hf := (bd D ht m Q j A G ‖G‖ (norm_nonneg _) (norm_le_pi_norm G)).1
  obtain ⟨B,hB,hfb⟩ := hf.bdd
  have hw := ofFree_continuous D.s hν
  have hs := run_eq_stamped w hν (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    hw.1.measurable hw.2.measurable 0 l T hu (σ x) h1 u huT htop huniq gs _
    hf.scalar_treeMeasurable B hB hfb
  rw [h0,he,hcur] at hs
  unfold expMarked expGate
  rw [gatedProductRun_clipped D ht Q G _ A _ gs _ (shape D j x hx).1.2]
  exact hs.symm

theorem expGateTrace (chart : ExpChartStatement) (slots : ExpSlotsStatement)
    (cont : ExpMarkedContinuousStatement) (matchGate : ExpMarkedMatchStatement) :
    ExpGateTraceStatement := by
  intro D ht hν m Q j A gs xs
  obtain ⟨T,u,σ,hu,hσ,he,huniq⟩ := chart j
  obtain ⟨l,rfl,hunused,htop⟩ := slots _ T xs
  refine ⟨expMarked D ht Q A gs l T σ u,cont D ht hν m Q j A gs l T σ u hunused hu hσ,?_⟩
  intro x hx
  obtain ⟨h0,h1,hcur,hT⟩ := he x
  exact matchGate D ht hν m Q j A gs l T σ u hunused hu htop x hx h0 h1 hcur hT (huniq D x hx)

end
end SKSharp
