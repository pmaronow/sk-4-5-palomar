module
public import SitesIntegratedRow
public import EnergyThermalWeightedResidual
public import EnergyDetachedWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Path
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false

theorem pairProjection_eq_cut (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q : Level) (w : ℝ) (j : ℕ) :
    pairProjection D p q w j =ᵐ[Path.law D] (Path.law D)[Path.sidePair D q w j|Path.past D (min p q)] := by
  have hp : pathPairRead D q (localPower D q w j) = Path.sidePair D q w j :=
    funext (pathPairRead_power D q w j)
  by_cases h : p < q
  · exact .of_forall fun ω => by simp only [pairProjection,projectedSidePair,ite_eq_left h,min_eq_left h.le,hp]
  · have hqp : q ≤ p := le_of_not_gt h
    have hm := Sides.side_known hN hρ q w j
    have hI : Integrable (Path.sidePair D q w j) (Path.law D) :=
      Integrable.of_bound ((hm.mono (Path.pastLe hN hρ q) le_rfl).aestronglyMeasurable)
        ((2/|w|)^j) (.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w j ω)]
          exact Path.sidePair_bound D q w j ω)
    exact .of_forall fun ω => by
      simp only [pairProjection,projectedSidePair,ite_eq_right h,min_eq_right hqp,hp,
        condExp_of_stronglyMeasurable (Path.pastLe hN hρ q) hm.stronglyMeasurable hI]

theorem weightedJ_eq_cut (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q : Level) (w : ℝ) (j : ℕ) :
    weightedJ D p q w j = weightedLongitudinal D p (Path.law D)[Path.sidePair D q w j|Path.past D (min p q)] := by
  obtain ⟨hm,hi,_,_⟩ := sidePair_projected_square_le D hN hρ (min p q) q w j
  rw [weightedLongitudinal_eq_form D hN hρ p hi (hm.mono (Path.pastMono D (min_le_left _ _)))]
  exact integral_congr_ae ((pairProjection_eq_cut D hN hρ p q w j).mono fun ω hω =>
    congrArg (fun r => r*Path.covarianceForm D p (Path.x D p ω) ω) hω)

end
end SKSharp.Energy
