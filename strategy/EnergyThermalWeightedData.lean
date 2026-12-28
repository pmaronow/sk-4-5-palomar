module
public import EnergyThermalWeightedTrace
public import EnergyThermalWeightedFuture

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

theorem rawThermalWeight_eq_projection (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    (w : ℝ) (j : ℕ) : (fun ω : Path.Point D => rawThermalWeight D p q w j ω) =ᵐ[Path.law D]
        pairProjection D p q w j :=
  rawSidePair_projected D hN ht p q (localPower D q w j)

theorem rawThermalWeight_data (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    (w : ℝ) (j : ℕ) :
    let H := rawThermalWeight D p q w j
    StronglyMeasurable[Path.past D p] (fun ω : Path.Point D => H ω) ∧
      MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D) ∧
      (∀ᵐ ω : Sample D ∂physicalLaw D, 0 ≤ H ω) ∧
      (∫ ω : Path.Point D, (H ω)^2 ∂Path.law D) ≤
        ∫ ω, Path.sidePair D q w (2*j) ω ∂Path.law D := by
  intro H
  have hd := sidePair_projected_square_le D hN ht (min p q) q w j
  have h₀ := hd.2.2.1
  have h₂ := hd.2.2.2
  have hCut := rawThermalWeight_eq_cut D hN ht p q w j
  have hm := (rawThermalWeight_adapted D p q w j).mono (rawPast_le D hN ht p) le_rfl
  obtain ⟨K,_,hBound⟩ := rawThermalWeight_bounded D p q w j
  have hmAll : Measurable (fun ω : Path.Point D => H ω) := hm.mono (Path.pastLe hN ht p) le_rfl
  refine ⟨hm.stronglyMeasurable,MemLp.of_bound hmAll.aestronglyMeasurable K hBound,?_,?_⟩
  · change ∀ᵐ ω : Path.Point D ∂Path.law D, 0 ≤ H ω
    filter_upwards [h₀,hCut] with ω hω hEq
    change 0 ≤ rawThermalWeight D p q w j ω
    rwa [hEq]
  · refine (integral_congr_ae (hCut.mono fun ω hω => congrArg (fun x : ℝ => x^2) hω)).trans_le h₂

theorem rawThermalWeight_weight {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : X → Level) (w : ℝ) (j : ℕ) {C E : ℝ}
    (hW : Moving.Weight (Path.law D) χ
      (fun z => (Path.law D)[Path.sidePair D (q z) w j|Path.past D (min (p z) (q z))]) C E) :
    Moving.Weight (Path.law D) χ (fun z (ω : Path.Point D) => rawThermalWeight D (p z) (q z) w j ω) C E := by
  refine ⟨hW.main,hW.error,.of_forall fun z => ?_,fun {Z M} hz => ?_⟩
  · obtain ⟨_,h₁,h₂,_⟩ := rawThermalWeight_data D hN ht (p z) (q z) w j
    exact ⟨h₁,h₂⟩
  · refine (hW.fixed hz).mono (.of_forall fun z => le_of_eq ?_)
    exact integral_congr_ae ((rawThermalWeight_eq_cut D hN ht (p z) (q z) w j).mono fun ω hω =>
      congrArg (fun x : ℝ => x^2*Z ω) hω)

theorem weightedLongitudinal_raw_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    (w : ℝ) (j : ℕ) :
    weightedLongitudinal D p (rawThermalWeight D p q w j) = weightedJ D p q w j := by
  rw [weightedJ_eq_cut D hN ht]
  unfold weightedLongitudinal
  exact integral_congr_ae ((rawThermalWeight_eq_cut D hN ht p q w j).mono fun ω hω =>
    congrArg (fun x : ℝ => x*(longitudinalResidual D p ω)^2) hω)

end
end SKSharp.Energy
