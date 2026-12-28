module
public import UWindowPriceArithmetic

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

structure CDFControls (D : Trial) (top C Δ : ℝ) : Prop where
  top_mem : top ∈ Ioo (0:ℝ) 1
  constant : 1 ≤ C
  width_nonneg : 0 ≤ Δ
  growth : ∀ x ∈ Icc (0:ℝ) 1, x ≤ C*(cdf D x+Δ)
  increment : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y+2*Δ ≤ top →
    cdf D y-cdf D x ≤ C*(y-x+Δ)

structure BandCell (D : Trial) (top A v : ℝ) (a b : Level) : Prop where
  floor : v ≤ cdf D a
  ceiling : cdf D b ≤ 2*v
  belowTop : (b:ℝ)+A^(-(13/25:ℝ)) ≤ top

theorem ChainCell.energy_geometry {D : Trial} {ζ : Measure Level} {W G A v top C Δ : ℝ}
    {a b : Level} {d : Flank.Chain D W G}
    (g : ChainCell d ζ a b (W/flankFactor A v) (fineDensity A v))
    (F : CDFControls D top C Δ) (B : BandCell D top A v a b)
    (hA : 1 ≤ A) (hv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1)
    (hW : W ≤ 1) (hScale : A^(367/100:ℝ) ≤ clockMass D.N D.β D.ρ*W^3)
    (n : ℕ)
    (hCutW : W ≤ cutoff C A v ((n:ℝ)+2))
    (hCutΔ : Δ ≤ cutoff C A v ((n:ℝ)+2)) (hΔtop : Δ ≤ top/8) :
    let k := (n:ℝ)+2
    let η := cutoff C A v k
    let P := tailConstant top C*k*Real.sqrt (v^2*tailFactor A v)
    Energy.ChainGeometry d η v P 1 (1/16) ∧
    (∀ i, (D.profile.val : Measure Level).real (Energy.nearSupport η (d.l (i+1)) (d.r (i+1))) ≤
      v/(20*k)) ∧
    ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2 := by
  let k := (n:ℝ)+2
  let η := cutoff C A v k
  let P := tailConstant top C*k*Real.sqrt (v^2*tailFactor A v)
  let K := fineDensity A v
  let H := flankFactor A v
  let V := clockMass D.N D.β D.ρ*W^3
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hk : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hK : 0 < K := by
    unfold K fineDensity
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA₀ _)) (Real.sqrt_pos.mpr hv₀)
  have hH : 0 < H := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  have hη := cutoff_pos (zero_lt_one.trans_le F.constant) hA₀ hv₀ (zero_lt_one.trans_le hk)
  have hP₀ : 0 ≤ tailConstant top C := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hP₀ (zero_le_one.trans hk)) (Real.sqrt_nonneg _)
  have hClockScale : 2*K*H*(1/8:ℝ) ≤ V*v^2 := by
    have h := (scale_products hA hv hv₁).2.trans (mul_le_mul_of_nonneg_left hScale (by norm_num : (0:ℝ) ≤ 4))
    have hh : K*H ≤ (4*V)*v^2 := (div_le_iff₀ (sq_pos_of_pos hv₀)).mp h
    linarith only [hh]
  have hClock := g.clock_gap hK hH hv₀ B.floor hClockScale
  have hFloor (i : ℕ) : v ≤ cdf D (d.l (i+1)) :=
    B.floor.trans (Paper.parisiCDF_monotone _ (g.cell (i+1)).1.1)
  have hTail (i : ℕ) (q : Level) (hq : q ∈ Icc (d.l (i+1)) (d.r (i+1))) :
      Energy.tailClock D η q ≤ P := by
    apply windowTail D (d.frame i).active F.constant F.top_mem hA hv₀ hv₁ hk hCutΔ hΔtop
      F.growth F.increment q
    · exact (hFloor i).trans (Paper.parisiCDF_monotone _ hq.1)
    · exact (Paper.parisiCDF_monotone _ (hq.2.trans (g.cell (i+1)).2.2)).trans B.ceiling
  have hNear (i : ℕ) : (D.profile.val : Measure Level).real
      (Energy.nearSupport η (d.l (i+1)) (d.r (i+1))) ≤ v/(20*k) := by
    have hTi : ((d.r (i+1)):ℝ)+A^(-(13/25:ℝ)) ≤ top :=
      (add_le_add_left (show ((d.r (i+1)):ℝ) ≤ b from (g.cell (i+1)).2.2) _).trans B.belowTop
    exact cutoff_near (d.frame (i+1)).ordered F.constant hA hv₀ hv₁ hk
      ((g.length (i+1)).trans hCutW) hCutΔ hTi F.increment
  refine ⟨⟨⟨d.active,hW⟩, hη, hv₀, hP, zero_le_one, by norm_num,
    fun i => g.leftNested (i+1),fun i => g.right_gap (div_pos d.active hH) hK (i+1),
    hFloor,hTail,fun i => by simpa only [one_mul] using g.length (i+1),?_⟩,hNear,hClock⟩
  intro i
  have h := hClock (i+1)
  have he : (1/8:ℝ)/(2:ℝ)^(i+1) = (1/16:ℝ)/(2:ℝ)^i := by
    rw [pow_succ]
    ring
  rwa [he,show i+1+1=i+2 by omega] at h

theorem ChainCell.upper_prices {D : Trial} {ζ : Measure Level} {W G A v top C Δ : ℝ}
    {a b : Level} {d : Flank.Chain D W G}
    (g : ChainCell d ζ a b (W/flankFactor A v) (fineDensity A v))
    (F : CDFControls D top C Δ) (B : BandCell D top A v a b)
    (hA : 1 ≤ A) (hv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1)
    (hW : W ≤ 1) (hScale : A^(367/100:ℝ) ≤ clockMass D.N D.β D.ρ*W^3)
    (n : ℕ)
    (hCutW : W ≤ cutoff C A v ((n:ℝ)+2))
    (hCutΔ : Δ ≤ cutoff C A v ((n:ℝ)+2)) (hΔtop : Δ ≤ top/8) :
    d.Prices n ((1024*energyConstant (tailConstant top C))*((n:ℝ)+2)^7) ∧
      ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2 := by
  let k := (n:ℝ)+2
  let K := fineDensity A v
  let H := flankFactor A v
  let V := clockMass D.N D.β D.ρ*W^3
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hK : 0 ≤ K := by unfold K fineDensity; positivity
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_nonneg hA₀.le _) hv₀.le
  have hV : 0 < V := mul_pos (Energy.clockMass_pos D (d.frame 0).active) (pow_pos d.active _)
  obtain ⟨hGeom,hNear,hClock⟩ := g.energy_geometry F B hA hv hv₁ hW hScale n hCutW hCutΔ hΔtop
  obtain ⟨hFree,hLength⟩ := g.density_scales
  have hPrice := hGeom.prices n (mul_nonneg (by norm_num) hH)
    (mul_nonneg (mul_nonneg (by norm_num) hK) hH) hV le_rfl hFree hLength hNear
  have hS : K*H^2*tailFactor A v ≤ 8*V :=
    (scale_products hA hv hv₁).1.trans (mul_le_mul_of_nonneg_left hScale (by norm_num))
  have hBound := chainPrice_le (T:=tailConstant top C) (A:=A) hA₀ hv₀ hv₁ hK hH hV hS n
  refine ⟨⟨hPrice.nonneg.trans hBound,?_⟩,hClock⟩
  intro i
  obtain ⟨E,hE,hPrice'⟩ := hPrice.pay i
  have hW₀ := d.active
  have hR := hW₀.le.trans (d.lower (n+2) (i+2))
  exact ⟨E,hE,hPrice'.trans (by gcongr)⟩

end
end SKSharp.UpperFlank
