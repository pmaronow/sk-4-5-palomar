module
public import SidesBand
public import UWindowLocal

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

open UpperFlank BudgetScale LowerChain

def upperCoeff (top C : ℝ) : ℝ :=
  endpointCoefficient 4 (131072*energyConstant (tailConstant top C)) (1/16)

theorem upperCoeff_pos (top C : ℝ) : 0 < upperCoeff top C :=
  endpointCoefficient_pos (by norm_num)
    (mul_nonneg (by norm_num) (energyConstant_pos _).le) (by norm_num)

theorem trimmed_band {ζ : Measure Level} {K F top : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hf : v ≤ cdf D a) (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    (hPrice : ∀ o : ℕ, (o:ℝ)+2 ≤ ((root n)⁻¹)^16 →
      d.Prices o ((1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7))
    (hk : 2 ≤ k) (hs : ((8*k:ℕ):ℝ) ≤ ((root n)⁻¹)^16) :
    Band D (trimmedCore ζ (W/F)) (2*k) (windowPrice k (upperCoeff top C)*W) v := by
  let o := 8*k-2
  have ho : o+2 = 8*k := by dsimp [o]; omega
  have ho' : (o:ℝ)+2 = 8*(k:ℝ) := by exact_mod_cast ho
  have hsmall : (o:ℝ)+2 ≤ ((root n)⁻¹)^16 := by rw [ho']; exact_mod_cast hs
  have hCost : (1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7 ≤
      131072*energyConstant (tailConstant top C)*(((2*k)*2:ℕ):ℝ)^7 := by
    rw [ho']
    push_cast
    exact le_of_eq (by ring)
  have h₀ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 0) (d.r 1) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^0).trans (hClock 0)
  have h₁ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 1) (d.r 2) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^1).trans (hClock 1)
  have hg := g.right_gap (div_pos d.active hF) hK
  obtain ⟨hdisp,hwin⟩ := chain_window (hPrice o hsmall) (by norm_num)
    (mul_nonneg (by norm_num) (energyConstant_pos _).le) (by norm_num)
    (g.leftNested 0) (g.leftNested 1) (hg 0) (hg 1) h₀ h₁ hk (by omega) hCost
  have he : Icc (d.l 0) (d.r 0) = trimmedCore ζ (W/F) := by
    rw [g.left,g.right,show trim (W/F) 0 = W/F by simp [trim]]
    rfl
  rw [← he]
  exact ⟨(d.frame 0).size,(d.frame 0).active,fun _ ha =>
    hf.trans (Paper.parisiCDF_monotone _ ((g.cell 0).1.1.trans ha.1)),
    ⟨_,_,(d.frame 0).ordered,Subset.rfl,hdisp⟩,hwin⟩

theorem trial_bands {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ top H : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ {ζ : Measure Level} [IsFiniteMeasure ζ] {a b : Level},
        ζ ≤ fineMeasure O D v → (∀ᵐ z ∂ζ, z ∈ Icc a b) →
        (b:ℝ)-(a:ℝ) ≤ W → BandCell D top A v a b → 2*(W/flankFactor A v) < ζ.real univ →
        ∀ k : ℕ, 2 ≤ k → ((8*k:ℕ):ℝ) ≤ ((root n)⁻¹)^16 →
          Band D (trimmedCore ζ (W/flankFactor A v)) (2*k) (windowPrice k H*W) v := by
  obtain ⟨top,C,Cw,Q,hTop,hC,hCw,hQ,h⟩ := trial_chain_windows hβ B
  refine ⟨top,upperCoeff top C,hTop,upperCoeff_pos _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn hnC
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hA' v hv hv₁ ζ hζFin a b hζ hSupport hLen hBand hMass k hk hs
  have hA : 1 ≤ ρ/hardStart n := (one_le_div (pow_pos (radius_pos hn) 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hK : 0 < fineDensity (ρ/hardStart n) v := by unfold fineDensity; positivity
  have hF : 0 < flankFactor (ρ/hardStart n) v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  obtain ⟨_,_,_,_,_,hChain⟩ := hnC ρ hρ hρ' O hO hOrd μ hPen hA' v hv hv₁
  obtain ⟨d,hd,hClock,hPrice⟩ := hChain hζ hSupport hLen hBand hMass
  exact trimmed_band hd hBand.floor hK hF hClock hPrice hk hs

end
end SKSharp.Sides
