module
public import UWindowPrepared
public import UWindowEndpoint

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

def trimmedCore (ζ : Measure Level) (m : ℝ) : Set Level :=
  Icc (restrictedQuantile ζ m) (restrictedQuantile ζ (ζ.real univ-m))

def momentConstant (top C : ℝ) : ℝ :=
  max 512 (8*LowerChain.endpointCoefficient 4 (131072*energyConstant (tailConstant top C)) (1/16))

theorem momentConstant_pos (top C : ℝ) : 0 < momentConstant top C :=
  (by norm_num : (0:ℝ) < 512).trans_le (le_max_left _ _)

set_option maxHeartbeats 1000000 in
theorem ChainCell.normalized_moments {n : ℕ} (hn : 0 < n)
    {D : Trial} {ζ : Measure Level} {a b q : Level} {W K F top C : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hW : radius n ≤ W) (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    (hPrice : ∀ o : ℕ, (o:ℝ)+2 ≤ ((root n)⁻¹)^16 →
      d.Prices o ((1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7))
    (hq : q ∈ trimmedCore ζ (W/F)) (k : ℕ) (hk : 2 ≤ k) :
    MomentBound (law D) k (fun ω => Y D q ω/W) (momentConstant top C*(k:ℝ)^7) ∧
      replicaMoment D q W k ≤ (momentConstant top C*(k:ℝ)^7)^k := by
  let Q := 1024*energyConstant (tailConstant top C)
  let H := momentConstant top C
  let o := 2*k-2
  have ho : o+2 = 2*k := by dsimp [o]; omega
  have ho' : (o:ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast ho
  by_cases hk₀ : ((2*k:ℕ):ℝ) ≤ ((root n)⁻¹)^16
  · have ha : q ∈ Icc (d.l 0) (d.r 0) := by
      rw [g.left,g.right,show trim (W/F) 0 = W/F by simp [trim]]
      exact hq
    have hq' := g.center hK hF ha
    have hClock₀ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 0) (d.r 1) := by
      apply (div_le_iff₀ (pow_pos d.active 2)).mpr
      exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^0).trans (hClock 0)
    have hClock' := hClock₀.trans (Energy.elapsedClock_left_le D ha.2
      (g.right_gap (div_pos d.active hF) hK 0).le)
    have hCost : Q*((o:ℝ)+2)^7 ≤ (128*Q)*(k:ℝ)^7 := by apply le_of_eq; rw [ho']; ring
    have hoSmall : (o:ℝ)+2 ≤ ((root n)⁻¹)^16 := by rw [ho']; exact_mod_cast hk₀
    obtain ⟨hS,hX⟩ := center_endpoint (hPrice o hoSmall) (by norm_num)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (energyConstant_pos _).le))
      (by norm_num) hq'.1 hq'.2 hClock' hk ho.ge hCost
    have hC : 8*LowerChain.endpointCoefficient 4 (128*Q) (1/16) ≤ H := by
      unfold H momentConstant Q
      rw [← mul_assoc,show (128:ℝ)*1024 = 131072 by norm_num]
      exact le_max_right _ _
    have hC' := mul_le_mul_of_nonneg_right hC (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 7)
    exact ⟨hS.enlarge hC',hX.trans (pow_le_pow_left₀ hS.nonneg hC' _)⟩
  · obtain ⟨hS,hX⟩ := normalized_trivial D q d.active k
    have hE : 4/W ≤ H*(k:ℝ)^7 := (normalized_large_order hn hW (lt_of_not_ge hk₀)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 7))
    exact ⟨hS.enlarge hE,hX.trans (pow_le_pow_left₀ hS.nonneg hE _)⟩

theorem trial_local_moments {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ top H : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ {ζ : Measure Level} [IsFiniteMeasure ζ] {a b : Level},
        ζ ≤ fineMeasure O D v → (∀ᵐ z ∂ζ, z ∈ Icc a b) →
        (b:ℝ)-a ≤ W → BandCell D top A v a b → 2*(W/flankFactor A v) < ζ.real univ →
        ∀ q ∈ trimmedCore ζ (W/flankFactor A v), ∀ k : ℕ, 2 ≤ k →
          MomentBound (law D) k (fun ω => Y D q ω/W) (H*(k:ℝ)^7) ∧
            replicaMoment D q W k ≤ (H*(k:ℝ)^7)^k := by
  obtain ⟨top,C,Cw,Q,hTop,hC,hCw,hQ,h⟩ := trial_chain_windows hβ B
  refine ⟨top,momentConstant top C,hTop,momentConstant_pos _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn hnC
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hA' v hv hv₁ ζ hζFin a b hζ hSupport hLen hBand hMass q hq k hk
  have hA : 1 ≤ ρ/hardStart n := (one_le_div (pow_pos (radius_pos hn) 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hK : 0 < fineDensity (ρ/hardStart n) v := by unfold fineDensity; positivity
  have hF : 0 < flankFactor (ρ/hardStart n) v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  obtain ⟨hW,_,_,_,_,hChain⟩ := hnC ρ hρ hρ' O hO hOrd μ hPen hA' v hv hv₁
  obtain ⟨d,hd,hClock,hPrice⟩ := hChain hζ hSupport hLen hBand hMass
  exact hd.normalized_moments hn hW hK hF hClock hPrice hq k hk

end
end SKSharp.UpperFlank
