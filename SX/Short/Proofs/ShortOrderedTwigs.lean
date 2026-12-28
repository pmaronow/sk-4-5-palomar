module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper UpperFlank BudgetScale
open scoped Classical Topology

public theorem ShortOrderedTwigs : SKSharp.ShortOrderedTwigsStatement := by
  intro hT s
  obtain ⟨L₀, G₀, _hL₀, _hG₀, hfam⟩ :=
    hT s.beta s.K s.B s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  unfold SKSharp.ShortBandFamily at hfam
  filter_upwards [Filter.eventually_ge_atTop ⌈max L₀ G₀⌉₊] with k hk
  filter_upwards [hfam] with n hn
  intro d hkA
  have hmk : max L₀ G₀ ≤ (k:ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk)
  have hLk : L₀ ≤ (k:ℝ) := le_trans (le_max_left _ _) hmk
  have hGk : G₀ ≤ (k:ℝ) := le_trans (le_max_right _ _) hmk
  have hLA : L₀ ≤ d.x.D.ρ / hardStart d.x.D.N := le_trans hLk hkA
  have hDN : d.x.D.N = n := d.x.time.1
  have hcap : d.x.D.ρ / hardStart d.x.D.N ≤ (radius d.x.D.N) ^ (-(7/20:ℝ)) := by
    have h := d.x.cap
    rw [hDN]
    rw [d.x.time.1] at h
    exact h
  have hpoly : d.x.D.ρ / hardStart d.x.D.N ≤ (ell n) ^ s.B := by
    have h := d.x.poly
    rw [d.x.time.1] at h
    rw [hDN]
    exact h
  have hn0 : 0 < d.x.D.N := by
    rw [d.f.size]
    omega
  have hr : 0 ≤ d.x.r := (radius_pos hn0).le
  have hA0 : 0 ≤ d.x.A := le_trans zero_le_one d.x.one
  have hρ : 0 < d.x.D.ρ := d.f.ht.1
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hM : 0 ≤ d.x.M := by
    show (0:ℝ) ≤ (d.x.D.N : ℝ) * (d.x.D.β ^ 2 * d.x.D.ρ)
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)
  have hY : 0 ≤ d.x.r ^ 4 * d.x.A ^ (-(3/100:ℝ)) + d.H / d.x.M :=
    add_nonneg (mul_nonneg (pow_nonneg hr 4) (Real.rpow_nonneg hA0 _)) (div_nonneg hH hM)
  have hfin := hn d.x.ρ d.x.hρ d.x.ht d.x.O d.x.time d.x.ordinary d.x.μ d.x.penalty
    d.x.controls d.x.delta hLA hcap hpoly d.x.i d.x.high d.x.band d.x.near d.x.U d.x.coarse
  have hout := hfin d.x.geometry d.f.m d.f.hm d.f.size d.f.ht d.f.hc
  obtain ⟨j, hj, hπ⟩ := d.pair.generated
  have hact := d.pair.actual
  rw [hπ] at hact
  have hres := hout j hj hact
  intro e
  unfold SKSharp.ShortOrderedData.Twigs
  intro l
  have hI := hres e.i e.j e.neq l.1 l.2.1 l.2.2.1 l.2.2.2
  obtain ⟨hint, hbd⟩ := hI
  unfold SKSharp.ShortOrderedData.Cost SKSharp.ShortOrderedData.χ
  rw [hπ]
  exact ⟨hint, le_trans hbd (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hGk (sq_nonneg _)) hY)⟩

end SKSharp.Short.Proofs
