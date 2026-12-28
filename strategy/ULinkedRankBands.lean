module
public import ULinkedRankCover

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

set_option maxHeartbeats 1600000 in
theorem trial_linked_rank_two_bands {T : Type*} [MeasurableSpace T] {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ top C H : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ k : ℕ, 2 ≤ k → ((8*k:ℕ):ℝ) ≤ ((root n)⁻¹)^16 →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} {x : T → ℝ} {q : T → Level} {w : ℝ},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            Sides.TwoBands D χ q (rankMark ζ w ∘ x) (2*k) (Sides.windowPrice k H*W) v
              ((1+6*C)*(1+v/W)) := by
  obtain ⟨top,C,Cw,Q,hTop,hC,hCw,hQ,hChains⟩ := trial_chain_windows hβ B
  refine ⟨top,C,Sides.upperCoeff top C,hTop,hC,Sides.upperCoeff_pos _ _,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hChains] with n hn hnChain
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hScale v hv hv₁ k hk hk₀ ν ζ hνFin hζFin hν hνBand hζ χ x q w hx hq hχ hqζ h₀ hw hLinked
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let m := W/flankFactor A v
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hFl : 0 < flankFactor A v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  have hK : 0 < fineDensity A v := by unfold fineDensity; positivity
  have hN : D.N = n := hO.1
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hρD : D.ρ ≤ 1/2 := hO.2.2.1.symm ▸ hρ'
  have hCDF := (trialCenterClock O D hρO (hN.symm ▸ hn) hρD hPen).2.2.2.2.1
  obtain ⟨hW,_,_,F,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen hScale v hv hv₁
  have hW₀ := hr.trans_le hW
  have hk₁ : 1 ≤ ((8*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 8*k)
  have hΔ := (hCut _ hk₁ hk₀).2.trans (cutoff_bounds hC hA hv₀.le hv₁ hk₁).2.2
  obtain ⟨M,E,hM,hMeas,hCover,hCells⟩ := linked_rank_cover hx hq hχ h₀ hw hLinked hW₀
    (div_pos hW₀ hFl) hv₀ hΔ F hCDF hνBand hζ hqζ
  have hBand (s : TrimCell D ν W m top A v) :
      Sides.Band D (trimmedCore (cellLaw ν W s.index) m) (2*k)
        (Sides.windowPrice k (Sides.upperCoeff top C)*W) v := by
    let _ : IsFiniteMeasure (cellLaw ν W s.index) := isFiniteMeasure_of_le ν (cellLaw_le ν W s.index)
    obtain ⟨d,hd,hClock,hPrice⟩ := hChain ((cellLaw_le ν W s.index).trans hν)
      s.support s.length s.band s.mass
    exact Sides.trimmed_band hd s.band.floor hK hFl hClock hPrice hk hk₀
  refine ⟨M,E,hM,hMeas,hCover,?_⟩
  intro i
  obtain ⟨s,t,hI⟩ := hCells i
  exact ⟨_,_,hBand s,hBand t,(ae_restrict_mem (hMeas i)).mono hI⟩

end
end SKSharp.UpperFlank
