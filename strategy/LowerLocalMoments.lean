module
public import LowerSignedPrices

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper
open scoped Topology

namespace SKSharp.LowerChain
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1400000

structure Supply (D : Trial) (u W Q ξ v : ℝ) : Prop where
  chain : ∃ c : Flank.Chain D W 264,
    (c.l 0:ℝ) = u-W ∧ (c.r 0:ℝ) = u+W ∧
    v ≤ cdf D (c.l 0) ∧
    (∀ q : Level, (q:ℝ) = u → q ∈ Icc (c.l 0) (c.r 0) ∧
      q < c.r 0 ∧ ξ/W^2 ≤ elapsedClock D q (c.r 0)) ∧
    (∀ i : ℕ, c.l (i+1) ≤ c.l i ∧ c.r i ≤ c.r (i+1)) ∧
    c.r 0 < c.r 1 ∧ c.r 1 < c.r 2 ∧
    ξ/W^2 ≤ elapsedClock D (c.r 0) (c.r 1) ∧
    ξ/W^2 ≤ elapsedClock D (c.r 1) (c.r 2) ∧
    ∀ k : ℕ, 2 ≤ k → ∃ (o : ℕ) (P : ℝ),
      c.Prices o P ∧ 2*k ≤ o+2 ∧ P ≤ Q*(k:ℝ)^7

theorem signed_local_supply {β : ℝ} (hβ : 1 < β) (J : Core β) {η : ℝ} (hη : 0 < η) :
    ∃ Q ξ v : ℝ, 0 ≤ Q ∧ 0 < ξ ∧ 0 < v ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ {x W : ℝ} {i : Fin ι} (q : Level),
          i ∈ retainedSet D J l L (radius n) η → x ∈ Icc (l i) (l i+L) →
          radius n ≤ W → |(q:ℝ)-x|+2*W ≤ η →
          |(q:ℝ)-x|+2*W ≤ 4096*(W^2/radius n) →
          Supply D q W Q ξ v := by
  obtain ⟨κ,C,K,σ,K₀,hκ,hC,hK,hσ,hK₀,H⟩ := signed_chain_inputs hβ J
  let v := κ*J.a
  let Ξ := β^2*v^2
  let ξ := Ξ/4
  let E := subdivisionCoefficient (min η (v/(40*K₀))) v ξ
  let Q := (128*K*C*E/β^2)*(2:ℝ)^7
  have hβ₀ := zero_lt_one.trans hβ
  have hv : 0 < v := mul_pos hκ J.start
  have hΞ : 0 < Ξ := by unfold Ξ; positivity
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hE : 0 < E := subdivisionCoefficient_pos (lt_min hη (by positivity)) hv hξ
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨Q,ξ,v,hQ,hξ,hv,?_⟩
  have hηn : ∀ᶠ n : ℕ in atTop, Real.sqrt (3*radius n) ≤ η := by
    filter_upwards [smallRadius.eventually_lt_const (show 0 < η^2/3 by positivity)] with n hn
    apply Real.sqrt_le_iff.mpr
    exact ⟨hη.le,by linarith only [hn]⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),scheduled_floor_eventually hβ hσ J.start,hηn]
    with n hn hnFloor hnη
  intro b hb D ι l B M L δ R d s hs hN hρ hFloor x W i q hi hx hWr hu hDist
  let u := (q:ℝ)
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hW : 0 < W := hr.trans_le hWr
  have hsFloor : D.s ≤ σ*J.a := hFloor.symm ▸ hnFloor b hb
  obtain ⟨hCDF,hDensity,hChain⟩ := H d hs hN hn hρ hsFloor
  obtain ⟨c,hGeom,hLevels,hClock⟩ := hChain hnη hi hx hWr hu hDist
  classical
  have hBuf := buffer_of_shift ((Finset.mem_filter.mp hi).2.1 hx) hu
  have hOrder : u-2*W ≤ u+2*W := by linarith only [hW]
  have hLo : J.a ≤ u-2*W := by
    linarith only [(hBuf (left_mem_Icc.mpr hOrder)).1,hη]
  have hUp : u+2*W ≤ 1 := by
    linarith only [(hBuf (right_mem_Icc.mpr hOrder)).2,J.interior,J.top.2,hη]
  have hMass₀ := LowerTruncation.parameter_mass hn₀ hN hρ
  have he : (LowerTruncation.parameter n)^192 = radius n^3 := by
    rw [show (192:ℕ) = 64*3 by decide,pow_mul,LowerTruncation.parameter_pow]
  rw [he,d.beta] at hMass₀
  have hMass : β^2 ≤ clockMass D.N D.β D.ρ*W^3 := by
    calc
      _ ≤ β^2*(W^3/radius n^3) := le_mul_of_one_le_right (sq_nonneg _)
        ((one_le_div (pow_pos hr 3)).mpr (pow_le_pow_left₀ hr.le hWr 3))
      _ = _ := by rw [d.beta,hMass₀]; ring
  have hL (j : ℕ) : J.a ≤ (c.l j:ℝ) := by linarith only [(hLevels j).2.1.1,hη]
  have hR (j : ℕ) : (c.r j:ℝ)+η ≤ J.c := by linarith only [(hLevels j).2.2.1.2]
  have hCC (j : ℕ) : (ξ/W^2)/(2:ℝ)^j ≤ elapsedClock D (c.r (j+1)) (c.r (j+2)) := by
    have heq : ξ/W^2 = β^2*κ^2*J.a^2/(4*W^2) := by unfold ξ Ξ v; ring
    exact heq ▸ hClock j
  have hLo' := J.start.le.trans hLo
  have hlv : (c.l 0:ℝ) = u-W := by
    rw [hGeom.left_eq,leftLevel_real hW.le hLo' hUp,halfWidth_zero]
  have hrv : (c.r 0:ℝ) = u+W := by
    rw [hGeom.right_eq,rightLevel_real hW.le hLo' hUp,halfWidth_zero]
  have hr₁ : (c.r 1:ℝ) = u+(2*W-W/2) := by
    rw [hGeom.right_eq,rightLevel_real hW.le hLo' hUp,halfWidth,pow_one]
  have hr₂ : (c.r 2:ℝ) = u+(2*W-W/4) := by
    rw [hGeom.right_eq,rightLevel_real hW.le hLo' hUp,halfWidth]
    norm_num
  have hr₀₁ : c.r 0 < c.r 1 := by change (c.r 0:ℝ) < c.r 1; linarith only [hrv,hr₁,hW]
  have hr₁₂ : c.r 1 < c.r 2 := by change (c.r 1:ℝ) < c.r 2; linarith only [hr₁,hr₂,hW]
  have hc₀ : ξ/W^2 ≤ elapsedClock D (c.r 0) (c.r 1) := by
    have hv' : v ≤ cdf D (c.r 0) :=
      (hLevels 0).2.2.2.trans (Paper.parisiCDF_monotone _ (hLevels 0).1)
    have hcc := Energy.elapsedClock_lower D (c.frame 0).active hv.le _ _ hr₀₁.le hv'
    refine le_trans ?_ hcc
    rw [hrv,hr₁,show u+(2*W-W/2)-(u+W)=W/2 by ring]
    unfold ξ Ξ
    rw [div_le_iff₀ (by positivity)]
    have hw := mul_le_mul_of_nonneg_right hMass (sq_nonneg v)
    linarith only [hw,mul_nonneg (sq_nonneg β) (sq_nonneg v)]
  have hc₁ := hCC 0
  rw [pow_zero,div_one] at hc₁
  refine ⟨c,hlv,hrv,(hLevels 0).2.2.2,?_,hGeom.nested hLo' hUp,hr₀₁,hr₁₂,hc₀,hc₁,?_⟩
  · intro z hz
    have hc := hGeom.center_clock J.start hκ hLo hUp (sq_pos_of_pos hβ₀) hMass hCDF z hz
    refine ⟨hc.1,hc.2.1,le_trans ?_ hc.2.2⟩
    exact div_le_div_of_nonneg_right (show Ξ/4 ≤ Ξ by linarith only [hΞ]) (sq_nonneg _)
  intro k hk
  let o := 2*k-2
  have hp : o+2 = 2*k := by dsimp [o]; omega
  have hp' : (o:ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast hp
  have hP := signed_prices_at_chain hGeom hC.le hK.le hη hK₀ hv hξ (sq_pos_of_pos hβ₀) hMass
    (J.start.le.trans hLo) hUp (fun j => (hLevels j).2.2.2) hL hR hCC hDensity o
  have hπ : 64*(1+((o:ℝ)+2)^2)*K*C*(E*((o:ℝ)+2)^5)/β^2 ≤ Q*(k:ℝ)^7 := by
    refine (local_price_bound hC.le hK.le hE.le (sq_pos_of_pos hβ₀) (by
      linarith [Nat.cast_nonneg (α:=ℝ) o])).trans_eq ?_
    unfold Q
    rw [hp',mul_pow]
    ring
  exact ⟨o,_,hP,hp.ge,hπ⟩

theorem signed_local_moments {β : ℝ} (hβ : 1 < β) (J : Core β) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ {x W : ℝ} {i : Fin ι} (q : Level),
          i ∈ retainedSet D J l L (radius n) η → x ∈ Icc (l i) (l i+L) →
          radius n ≤ W → |(q:ℝ)-x|+2*W ≤ η →
          |(q:ℝ)-x|+2*W ≤ 4096*(W^2/radius n) →
          ∀ k : ℕ, 2 ≤ k →
          MomentBound (law D) k (fun ω => Y D q ω/W) (H*(k:ℝ)^7) ∧
            replicaMoment D q W k ≤ (H*(k:ℝ)^7)^k := by
  obtain ⟨Q,ξ,v,hQ,hξ,_,h⟩ := signed_local_supply hβ J hη
  refine ⟨endpointCoefficient 264 Q ξ,endpointCoefficient_pos (by norm_num) hQ hξ,?_⟩
  filter_upwards [h] with n hn
  intro b hb D ι l B M L δ R d s hs hN hρ hFloor x W i q hi hx hWr hu hDist k hk
  obtain ⟨_,_,_,_,hc,_,_,_,_,_,hp⟩ :=
    (hn b hb d hs hN hρ hFloor q hi hx hWr hu hDist).chain
  obtain ⟨o,P,hP,ho,hπ⟩ := hp k hk
  obtain ⟨h₁,h₂,h₃⟩ := hc q rfl
  exact center_endpoint_poly hP (by norm_num) hQ hξ h₁ h₂ h₃ hk ho hπ

end
end SKSharp.LowerChain
