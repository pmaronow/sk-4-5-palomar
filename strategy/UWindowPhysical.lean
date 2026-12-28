module
public import UWindowTail

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem ChainCell.right_gap {D : Trial} {ζ : Measure Level} {W G m K : ℝ} {a b : Level}
    {d : Flank.Chain D W G} (g : ChainCell d ζ a b m K) (hm : 0 < m) (hK : 0 < K) (i : ℕ) :
    d.r i < d.r (i+1) := by
  change (d.r i:ℝ) < (d.r (i+1):ℝ)
  exact lt_of_sub_pos ((div_pos (trim_pos hm i) (by positivity)).trans_le (g.rightGap i))

theorem ChainCell.clock_gap {D : Trial} {ζ : Measure Level} {W G K F v ξ : ℝ} {a b : Level}
    {d : Flank.Chain D W G} (g : ChainCell d ζ a b (W/F) K) (hK : 0 < K) (hF : 0 < F)
    (hv : 0 < v) (hCDF : v ≤ cdf D a)
    (hPrice : 2*K*F*ξ ≤ clockMass D.N D.β D.ρ*W^3*v^2) (i : ℕ) :
    ξ/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2 := by
  have hW := d.active
  have hρ := (d.frame i).active
  have hM := Energy.clockMass_pos D hρ
  have hm := div_pos hW hF
  have hGap := g.right_gap hm hK i
  have hCDF' := hCDF.trans (Paper.parisiCDF_monotone _ (g.cell i).2.1)
  have hClock := Energy.elapsedClock_lower D hρ hv.le (d.r i) (d.r (i+1)) hGap.le hCDF'
  have hD : (clockMass D.N D.β D.ρ*v^2)*(trim (W/F) i/(2*K)) ≤
      elapsedClock D (d.r i) (d.r (i+1)) :=
    (mul_le_mul_of_nonneg_left (g.rightGap i) (by positivity)).trans hClock
  have he : (clockMass D.N D.β D.ρ*v^2)*(trim (W/F) i/(2*K))*W^2 =
      (clockMass D.N D.β D.ρ*W^3*v^2)/(2*K*F)/(2:ℝ)^i := by
    unfold trim
    field_simp
  exact (div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 2*K*F)).mpr
    (hPrice.trans_eq' (by ring))) (by positivity)).trans
      (he ▸ mul_le_mul_of_nonneg_right hD (sq_nonneg _))

theorem ChainCell.density_scales {D : Trial} {ζ : Measure Level} {W G K F : ℝ} {a b : Level}
    {d : Flank.Chain D W G} (g : ChainCell d ζ a b (W/F) K) :
    (∀ i, d.K i ≤ (4*F/W)*(2:ℝ)^i) ∧ (∀ i, d.H i ≤ (4*K*F/W)*(2:ℝ)^i) := by
  constructor <;> intro i
  · rw [g.densityFree,trim]
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    exact le_of_eq (by ring)
  · rw [g.densityLength,trim]
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    exact le_of_eq (by ring)

theorem ChainCell.center {D : Trial} {ζ : Measure Level} {W G K F : ℝ} {a b : Level}
    {d : Flank.Chain D W G} (g : ChainCell d ζ a b (W/F) K) (hK : 0 < K) (hF : 0 < F)
    {q : Level} (hq : q ∈ Icc (d.l 0) (d.r 0)) :
    q ∈ Icc (d.l 1) (d.r 1) ∧ q < d.r 1 := by
  have hR := g.right_gap (div_pos d.active hF) hK 0
  exact ⟨⟨(g.leftNested 0).trans hq.1,hq.2.trans hR.le⟩,hq.2.trans_lt hR⟩

end
end SKSharp.UpperFlank
