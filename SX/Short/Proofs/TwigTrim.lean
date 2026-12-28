module
public import SX.Short.Statements.TwigCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper
open SKSharp.Path SKSharp.BudgetScale SKSharp.UpperFlank

public theorem TwigTrim : SKSharp.Twig.TrimStatement := by
  intro f
  unfold SKSharp.Twig.Often
  filter_upwards [trial_trimmed_replica_moments f.β₁ f.hC f.hQ f.htop,
    polylog_to_root (A := 240) (by norm_num) 1, eventually_ge_atTop (2:ℕ)]
    with n hMomN hRootN hn2 b hb
  subst hb
  unfold SKSharp.Twig.Trim
  have hN : (atProfile b.O b.μ).N = b.n := b.node.1
  have hT : (atProfile b.O b.μ).ρ = b.ρ := b.node.2.2.1
  have hn0 : 0 < b.n := by omega
  have hDρ : (atProfile b.O b.μ).ρ ≤ 1/2 := by rw [hT]; exact b.half
  have hN2 : 2 ≤ (atProfile b.O b.μ).N := by rw [hN]; exact hn2
  have hρO : hardStart b.O.N ≤ b.O.ρ := by
    rw [b.node.1, b.node.2.2.1]; exact b.hρ
  have hCDF : Continuous (fun q : Level => cdf (atProfile b.O b.μ) q) := by
    obtain ⟨clock, mass⟩ := trialCenterClock b.O (atProfile b.O b.μ) hρO hN2 hDρ b.pen
    rw [show (fun q : Level => cdf (atProfile b.O b.μ) q) =
      scalarFullCDF (atProfile b.O b.μ) ∘ varianceMap (atProfile b.O b.μ) from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  have hUp : b.ρ / hardStart b.n ≤ radius b.n ^ (-(7/20:ℝ)) := by
    have h := b.upper
    rw [hN, hT] at h
    exact h
  have hFl : (b.ρ / hardStart b.n) ^ (-(501/500:ℝ)) ≤ bandValue (atProfile b.O b.μ).s b.h := by
    have h := b.floor
    rw [hN, hT] at h
    exact h
  have hνle := baseBand_le b.O (atProfile b.O b.μ) f.top (b.ρ / hardStart b.n) b.h
  have hνF := hνle.2.trans Measure.restrict_le_self
  have := freeMeasure_finite_reserve (atProfile b.O b.μ)
  have : IsFiniteMeasure (baseBand b.O (atProfile b.O b.μ) f.top (b.ρ / hardStart b.n) b.h) :=
    isFiniteMeasure_of_le _ hνF
  obtain ⟨-, -, -, htrimRaw, -⟩ := b.geometry
  have htrim : b.η ≤ trimmedMeasure
      (baseBand b.O (atProfile b.O b.μ) f.top (b.ρ / hardStart b.n) b.h)
      (SKSharp.UpperFlank.width (radius b.n) (b.ρ / hardStart b.n))
      (SKSharp.UpperFlank.width (radius b.n) (b.ρ / hardStart b.n) /
        flankFactor (b.ρ / hardStart b.n) (bandValue (atProfile b.O b.μ).s b.h)) := by
    rw [hN, hT] at htrimRaw
    exact htrimRaw
  have : IsFiniteMeasure b.η :=
    isFiniteMeasure_of_le _ (htrim.trans (Measure.restrict_le_self.trans hνF))
  have hνae := baseBand_ae b.O (atProfile b.O b.μ) f.top (b.ρ / hardStart b.n) b.h hCDF
  have key := hMomN b.ρ b.hρ b.half b.O b.node b.ordinary b.μ b.pen _ b.cdfCtrl b.widthCtrl
    hUp _ hFl b.cap (ν := baseBand b.O (atProfile b.O b.μ) f.top (b.ρ / hardStart b.n) b.h)
    (ζ := b.η) hνle.1 hνae htrim
  have hWeq : b.W = SKSharp.UpperFlank.width (radius b.n) (b.ρ / hardStart b.n) := by
    show SKSharp.UpperFlank.width (radius (atProfile b.O b.μ).N)
      ((atProfile b.O b.μ).ρ / hardStart (atProfile b.O b.μ).N) = _
    rw [hN, hT]
  have hdEq : b.d = shortResponseDepth b.n := by
    show shortResponseDepth (atProfile b.O b.μ).N = _
    rw [hN]
  rw [hWeq, hdEq]
  filter_upwards [key] with q hq
  intro k hk2 hk20
  have hkR : (k:ℝ) ≤ 20 * ((shortResponseDepth b.n : ℝ) + 2) := by exact_mod_cast hk20
  have hsize := shortResponseDepth_size hn0
  have he1 : 1 ≤ ell b.n := ell_ge_one hn0
  have ht : (ell b.n) ^ (1/3:ℝ) ≤ ell b.n := by
    simpa using Real.rpow_le_rpow_of_exponent_le he1 (show (1/3:ℝ) ≤ 1 by norm_num)
  have hR : 240 * ell b.n ≤ (root b.n)⁻¹ := by simpa using hRootN
  have hk : ((2*k:ℕ):ℝ) ≤ (root b.n)⁻¹ := by
    push_cast
    linarith
  exact hq k hk2 hk

end SKSharp.Short.Proofs
