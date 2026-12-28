module
public import WeakClockSigned
public import LowerGlobal
public import Lower

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

theorem signed_uniform {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (b : ℝ), 1 ≤ b →
      ∀ {D : Trial} {i : ℕ} {l : Fin i → ℝ} {B M L δ R : ℝ}
          (_design : Design D J l B M L δ R) {v : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ v →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        R ≤ radius n → defect D ≤ A*(radius n)^2 →
        WeakClock D ∧ (∀ q, freeMeasure D {q}=0) ∧ VarianceClockMassTransport D ∧
        ∀ p : Level, |(varianceMap D p:ℝ)-(p:ℝ)| ≤ H*Real.sqrt (radius n) := by
  obtain ⟨H,hH,h⟩ := signed_global_estimates hβ J
  refine ⟨H,hH,fun A => ?_⟩
  have hsmall : Tendsto (fun n => radius n^2) atTop (𝓝 0) := by simpa using smallRadius.pow 2
  filter_upwards [h A 1,eventually_ge_atTop (2:ℕ),hsmall.eventually (gt_mem_nhds
    (show (0:ℝ)<1/2 by norm_num))] with n hn hn₀ hsmall
  intro b hb D i l B M L δ R d v hf hN hρ hs hR hD
  have ht : D.ρ∈Ioc (0:ℝ) (1/2) := hρ.symm ▸
    (show radius n^2∈Ioc (0:ℝ) (1/2) from ⟨pow_pos (radius_pos (by omega)) _,le_of_lt hsmall⟩)
  obtain ⟨hc,ha,hm⟩ := signed hβ d hf (hN.symm ▸ hn₀) ht
  exact ⟨hc,ha,hm,hc.deviation_le_of_support (by positivity) fun q hq =>
    (hn b hb d hf hN hρ hs hR hD q (LowerDensity.signed_support_top d hf hq)).1⟩

end
end SKSharp.WeakClock
