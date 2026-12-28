module
public import SX.Expand.Statements.Endpoints

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

theorem expChargeLimit (scalar : ExpScalarLimitStatement) (phys : ExpPhysicalLimitStatement) :
    ExpChargeLimitStatement := by
  intro D ht m Q j A G g hg U r v hv
  exact (scalar D m Q j A U r v hv).mul (phys D ht j A G g hg U r v hv)

theorem expChargeBound : ExpChargeBoundStatement := by
  intro D ht m Q j A G C hC hG
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  have hb (z : JointName j → Bool) : |pair a b z| ≤ 1 := (pair_abs a b z).le
  refine ⟨(scalar_admissible Q D.profile.val _ hb A).mul
    (clippedProductMoment_admissible D ht D.profile.val G hC hG A),fun T => ?_⟩
  rw [expCharge,norm_mul]
  exact mul_le_mul ((Real.norm_eq_abs _).trans_le (abs_scalarFactor Q D.profile.val _ hb A T))
    (clippedProductMoment_bound D ht D.profile.val G hC hG A T) (norm_nonneg _)
    (by unfold cumulantBound; positivity)

theorem expSequenceBound : ExpSequenceBoundStatement := by
  intro j N G g hG
  obtain ⟨B,hB⟩ := hG.norm.bddAbove_range
  exact ⟨max B ‖g‖,(norm_nonneg _).trans (le_max_right _ _),
    fun n w => (norm_le_pi_norm (G n) w).trans ((hB ⟨n,rfl⟩).trans (le_max_left _ _)),
    fun w => (norm_le_pi_norm g w).trans (le_max_right _ _)⟩

theorem expNamedContinuity (chart : ExpChartStatement) (labels : ExpPhysLabelsStatement)
    (data : ExpPhysJointDataStatement) (phys : ExpPhysicalLimitStatement) :
    ExpNamedContinuityStatement := by
  intro D ht j
  obtain ⟨T,_,σ,_,hσ,he,_⟩ := chart j
  have h : Continuous (fun z : ExpParameters D j => expPhysical D ht ∅ z.2 (jointTree z.1)) := by
    apply continuous_iff_seqContinuous.mpr
    intro z x hz
    have hclock (p : Level) : Tendsto (fun n => σ (z n).1 p) atTop (𝓝 (σ x.1 p)) :=
      (hσ p).continuousAt.tendsto.comp hz.fst_nhds
    have hlim := phys D ht j ∅ (fun n => (z n).2) x.2 hz.snd_nhds T _ _ hclock
    simpa only [Function.comp_def,fun y => (he y).2.2.2] using hlim
  refine h.continuousOn.congr ?_
  intro z hz
  have hf : (jointTree z.1).forward 0 := (data j z.1 hz.1.1 (labels j z.1)).2.1
  dsimp only [expPhysical]
  rw [clippedProductMoment_eq D ht z.2 ∅ _ hf]
  simp only [jointExpect,productMoment,Finset.prod_empty,mul_one]

end
end SKSharp
