module
public import LowerSignedEnergyGeometry
public import LowerChainEndpoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem signed_prices_at_chain {D : Trial} {u W G C K η K₀ v ξ l r m : ℝ}
    {d : Flank.Chain D W G} (F : Geometry d u C K)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hη : 0 < η) (hK₀ : 0 < K₀) (hv : 0 < v) (hξ : 0 < ξ)
    (hm : 0 < m) (hM : m ≤ clockMass D.N D.β D.ρ*W^3)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (hCDF : ∀ j, v ≤ cdf D (d.l j))
    (hl : ∀ j, l ≤ (d.l j:ℝ)) (hr : ∀ j, (d.r j:ℝ)+η ≤ r)
    (hClock : ∀ i, (ξ/W^2)/(2:ℝ)^i ≤ elapsedClock D (d.r (i+1)) (d.r (i+2)))
    (hDensity : ∀ {x y : Level} {δ : ℝ}, 0 ≤ δ → x ≤ y → l ≤ (x:ℝ) → (y:ℝ)+δ ≤ r →
      (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤ K₀*((y:ℝ)+δ-(x:ℝ))) (n : ℕ) :
    let e := subdivisionCoefficient (min η (v/(40*K₀))) v ξ
    d.Prices n (64*(1+((n:ℝ)+2)^2)*K*C*(e*((n:ℝ)+2)^5)/m) := by
  let p := (n:ℝ)+2
  let base := min η (v/(40*K₀))
  let δ := base/p
  let P := Real.sqrt (1/(v^2*δ))
  let E := subdivisionCoefficient base v ξ
  let M := clockMass D.N D.β D.ρ
  have hp : 0 < p := by unfold p; positivity
  have hbase : 0 < base := lt_min hη (by positivity)
  have hδ : 0 < δ := div_pos hbase hp
  have hE : 0 < E := subdivisionCoefficient_pos hbase hv hξ
  have hρ : 0 < D.ρ := (d.frame 0).active
  have hM₀ : 0 < M := Energy.clockMass_pos D hρ
  have hg := energyGeometry_of_signed F hδ hv hξ hu₀ hu₁ hCDF hClock
  have hN := hg.energy_subdivision n (fun i =>
    near_cut_input hK₀ hη hv (hl (i+1)) (hr (i+1)) hDensity n)
  have he : Energy.chainPrefactor (16*(1/δ+1)) v P 4 ξ n/M =
      16*(1/δ+1)*Energy.radiusEnergyPrice D v P 4 ξ n := by
    unfold Energy.chainPrefactor Energy.radiusEnergyPrice M
    ring
  have hP : Energy.chainPrefactor (16*(1/δ+1)) v P 4 ξ n/M ≤ (E*p^5)/M := by
    rw [he]
    have h := subdivision_price_bound D hρ hbase hv hξ n 0
    change 16*(1/δ+1)*Energy.radiusEnergyPrice D v P 4 (ξ/(2:ℝ)^0) n ≤ (E/M)*p^5*(2:ℝ)^0 at h
    rw [pow_zero,div_one,mul_one,div_mul_eq_mul_div] at h
    exact h
  apply F.prices hC hK (by positivity : 0 ≤ E*p^5) hm hM n
  intro i
  refine (hN i).enlarge ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity))
    (d.active.le.trans (d.lower (n+2) (i+2)))

end
end SKSharp.LowerChain
