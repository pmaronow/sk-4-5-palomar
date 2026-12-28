module
public import LowerSignedEnergyInput
public import EnergyChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem energyGeometry_of_signed {D : Trial} {W G u C K η v ξ : ℝ}
    {d : Flank.Chain D W G} (F : Geometry d u C K)
    (hη : 0 < η) (hv : 0 < v) (hξ : 0 < ξ)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (hCDF : ∀ j, v ≤ cdf D (d.l j))
    (hClock : ∀ i, (ξ/W^2)/(2:ℝ)^i ≤ elapsedClock D (d.r (i+1)) (d.r (i+2))) :
    Energy.ChainGeometry d η v (Real.sqrt (1/(v^2*η))) 4 ξ := by
  have hW := d.active
  have hw₁ : W ≤ 1 := by linarith only [hu₀,hu₁,hW]
  refine ⟨⟨hW,hw₁⟩,hη,hv,Real.sqrt_nonneg _,by norm_num,hξ,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (F.nested hu₀ hu₁ (i+1)).1
  · intro i
    have hp := rightLevel_gap hW hu₀ hu₁ i
    change (d.r (i+1):ℝ) < d.r (i+2)
    rw [F.right_eq]
    linarith only [hp,gap_pos hW i]
  · exact fun i => hCDF (i+1)
  · intro i q hq
    exact Energy.tailClock_bound D (d.frame i).active hη hv q
      ((hCDF (i+1)).trans (Paper.parisiCDF_monotone _ hq.1))
  · intro i
    rw [F.left_eq,F.right_eq]
    exact (chain_interval hW hu₀ hu₁ (i+1)).2.2
  · exact fun i => geom_clock_product hW i (hClock i)

end
end SKSharp.LowerChain
