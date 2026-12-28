module
public import EnergyThermalWeightedRank
public import HeatFarReadout

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem sidePair_integral_eq_replicaMoment (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level)
    (w : ℝ) (j : ℕ) : (∫ ω, Path.sidePair D q w j ω ∂Path.law D) = replicaMoment D q w j := by
  let f := fun z : PairSpin D => |(overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^j
  have hi := (finiteObservable (P := branchLaw D q) (branch_pair D) f).integrable le_top
  have h := branch_replica hN ht q f
  rw [Measure.integral_compProd hi] at h
  have h' : (∫ ω, oneLeaf D q w j ω ∂Path.law D) = replicaMoment D q w j := by
    simpa only [oneLeaf,Path.read,Path.X,f,replicaMoment] using h
  exact (integral_congr_ae (sidePair_cond hN ht q w j)).trans
    ((integral_condExp (Path.pastLe hN ht q)).trans h')

theorem projectedSidePair_sq_le (D : Trial) (q t : Level) (w : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂Path.law D, ((Path.law D)[Path.sidePair D q w j|Path.past D t] ω)^2 ≤
      (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t] ω := by
  let P := Path.law D
  have _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hb (k : ℕ) : MemLp (Path.sidePair D q w k) ⊤ P :=
    MemLp.of_bound ((Path.sidePair_meas D w k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((2/|w|)^k) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w k ω)]
        exact Path.sidePair_bound D q w k ω)
  have hs := Power.boundedPow (hb j) 2
  have hI : Integrable (fun x => ‖Path.sidePair D q w j x‖ ^ (2:ℝ)) P := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hs.integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hj := _root_.Integrable.norm_condExp_rpow_le (m := Path.past D t) (by norm_num : (1:ℝ) ≤ 2) hI
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hj
  have hc := condExp_mono (m := Path.past D t) (hs.integrable le_top) ((hb (2*j)).integrable le_top)
    (.of_forall (sidePair_square_le_double D q w j))
  filter_upwards [hj,hc] with ω hω hh
  exact hω.trans hh

theorem projectedSidePair_weight {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (t p : X → Level)
    (w : ℝ) (j : ℕ) {b : Budget} (hd : b.Valid D χ t) (hw : b.w = w) (hj : b.j+1=2*j)
    {u : ℝ} (hu : 0 < u) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) :
    Moving.Weight (Path.law D) χ
      (fun z => (Path.law D)[Path.sidePair D (t z) w j|Path.past D (min (p z) (t z))])
      (primary b u) (secondary b u) := by
  have hR : ∀ᵐ z ∂χ, Readout D b (t z) 0
      ((Path.law D)[Path.sidePair D (t z) b.w (b.j+1)|Path.past D (min (p z) (t z))]) := by
    filter_upwards [hCut] with z hz
    have hh : 0 ≤ b.h := hd.localEstimates.hh
    exact sidePair_project_readout D hN ht b hh (hz.min (Moving.eligible.self hh))
  have hc := cost_cut hd hu 0 (hR.mono fun _ hz => hz.atCut)
  rw [hw,hj] at hc
  refine hc.toWeight (.of_forall fun z => ?_)
  have hd := sidePair_projected_square_le D hN ht (min (p z) (t z)) (t z) w j
  exact ⟨hd.2.1,hd.2.2.1,projectedSidePair_sq_le D (t z) (min (p z) (t z)) w j⟩

end
end SKSharp.Energy
