module
public import LowerChainEnergyGeometry
public import LowerChainPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

theorem buffer_of_shift {β η u W x : ℝ} {J : Core β}
    (hx : x ∈ Icc (J.a+2*η) (J.c-2*η)) (h : |u-x|+2*W ≤ η) :
    Icc (u-2*W) (u+2*W) ⊆ Icc (J.a+η) (J.c-η) := by
  intro z hz
  exact ⟨by linarith only [hz.1,hx.1,h,neg_le_abs (u-x)],
    by linarith only [hz.2,hx.2,h,le_abs_self (u-x)]⟩

theorem signed_chain_inputs {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ κ C K δ K₀ : ℝ, 0 < κ ∧ 0 < C ∧ 0 < K ∧ 0 < δ ∧ 0 < K₀ ∧
      ∀ {n : ℕ} {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L a R : ℝ},
      Design D J l B M L a R → ∀ {s : Fin ι → Bool},
      Formula D.profile (J.spreadCDF D.s R) l L a s →
      D.N = n → 2 ≤ n → D.ρ = radius n^2 →
      D.s ≤ δ*J.a →
      let r := radius n
      (∀ q ∈ Icc (0:ℝ) 1, κ*q ≤ cdf D q) ∧
      (∀ {a' b' : Level} {η' : ℝ}, 0 ≤ η' → a' ≤ b' → J.a ≤ (a':ℝ) → (b':ℝ)+η' ≤ J.c →
        (D.profile.val : Measure Level).real (Energy.nearSupport η' a' b') ≤ K₀*((b':ℝ)+η'-(a':ℝ))) ∧
      ∀ {η x u W : ℝ} {i : Fin ι}, Real.sqrt (3*r) ≤ η →
        i ∈ retainedSet D J l L r η → x ∈ Icc (l i) (l i+L) → r ≤ W →
        |u-x|+2*W ≤ η → |u-x|+2*W ≤ 4096*(W^2/r) →
        ∃ c : Flank.Chain D W 264, Geometry c u C K ∧
          (∀ j, c.l j ≤ c.r j ∧
            (c.l j:ℝ) ∈ Icc (J.a+η) (J.c-η) ∧ (c.r j:ℝ) ∈ Icc (J.a+η) (J.c-η) ∧
              κ*J.a ≤ cdf D (c.l j:ℝ)) ∧
          ∀ j, (β^2*κ^2*J.a^2/(4*W^2))/(2:ℝ)^j ≤ elapsedClock D (c.r (j+1)) (c.r (j+2)) := by
  classical
  obtain ⟨κ,C,K,hκ,hC,hK,H⟩ := signed_supply hβ J
  obtain ⟨k,K₀,hk,hK₀,hDen⟩ := signed_free_density hβ J
  let δ := min (2*κ) k
  have hδ : 0 < δ := lt_min (by positivity) hk
  refine ⟨κ,C,K,δ,K₀,hκ,hC,hK,hδ,hK₀,?_⟩
  intro n D ι l B M L a R d s hs hN hn hρ hfloor
  dsimp only
  have hn₀ : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  let r := radius n
  have hr : 0 < r := radius_pos hn₀
  have hr₁ : r ≤ 1 := radius_le hn₀
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hβD : 1 < D.β := d.beta.symm ▸ hβ
  have hFloor : D.s/(2*κ) ≤ J.a := (div_le_iff₀ (by positivity : 0 < 2*κ)).mpr
    (hfloor.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) J.start.le).trans_eq (by ring)))
  have hFloor' : D.s/k ≤ J.a := (div_le_iff₀ hk).mpr
    (hfloor.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) J.start.le).trans_eq (by ring)))
  have hW := H d hs
  have hDen' := hDen d hs J.start J.width.le hFloor' d.top
  refine ⟨hW.1,?_,?_⟩
  · intro a' b' η' hη' hab' ha' hb'
    exact near_mass_of_density hK₀.le hη' hab' hDen' ha' hb'
  intro η x u W i hη hi hx hWr hShift hDist
  have hW₀ : 0 < W := hr.trans_le hWr
  have hη₀ : 0 ≤ η := (Real.sqrt_nonneg _).trans hη
  have hbuf := buffer_of_shift ((Finset.mem_filter.mp hi).2.1 hx) hShift
  have h := (show u-2*W ≤ u+2*W by linarith only [hW₀])
  have hLo := (hbuf (left_mem_Icc.mpr h)).1
  have hHi := (hbuf (right_mem_Icc.mpr h)).2
  have hLo' : J.a ≤ u-2*W := by linarith only [hLo,hη₀]
  have hHi' : u+2*W ≤ J.c := by linarith only [hHi,hη₀]
  have hu₀ : 0 ≤ u-2*W := J.start.le.trans hLo'
  have hu₁ : u+2*W ≤ 1 := hHi'.trans (J.interior.trans J.top.2).le
  have hSupply := hW.2 (J.start.trans_le hLo') (hFloor.trans hLo') (hHi'.trans d.top)
  obtain ⟨c,hc⟩ := retained_chain d.tiling hN' hβD hρ' hr hr₁ hη hi hx hWr hbuf hDist hC.le hK.le hSupply
  have hChain (j : ℕ) :
      (c.l j:ℝ) ∈ Icc (u-2*W) (u+2*W) ∧ (c.r j:ℝ) ∈ Icc (u-2*W) (u+2*W) := by
    rw [hc.left_eq,hc.right_eq]
    obtain ⟨ha,hb,_⟩ := chain_interval hW₀ hu₀ hu₁ j
    exact ⟨⟨ha.1,ha.2.trans (by linarith only [hW₀])⟩,
      ⟨(by linarith only [hW₀] : u-2*W ≤ u+W).trans hb.1,hb.2⟩⟩
  refine ⟨c,hc,fun j => ?_,fun j => ?_⟩
  · have hL := hChain j
    exact ⟨(c.frame j).ordered,hbuf hL.1,hbuf hL.2,
      (mul_le_mul_of_nonneg_left (hLo'.trans hL.1.1) hκ.le).trans (hW.1 _ (c.l j).prop)⟩
  · have h := hc.physical_clock_gap hn₀ hN hρ hWr J.start hκ hLo' hu₁ hW.1 j
    rwa [d.beta] at h

theorem scheduled_floor_eventually {β δ x : ℝ} (hβ : 1 < β) (hδ : 0 < δ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 1 ≤ b → (radius n^4/b^10)/β ≤ δ*x := by
  have h : Tendsto (fun n : ℕ => radius n^4) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (4:ℕ) ≠ 0)] using smallRadius.pow 4
  filter_upwards [h.eventually_lt_const (mul_pos hδ hx),
    eventually_gt_atTop (0:ℕ)] with n hn hn' b hb
  have hr := radius_pos hn'
  exact (div_le_self (by positivity) hβ.le).trans
    ((div_le_self (pow_nonneg hr.le 4) (one_le_pow₀ hb)).trans hn.le)

end
end SKSharp.LowerChain
