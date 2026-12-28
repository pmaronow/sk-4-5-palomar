module
public import SX.Lower.Statements.Start
public import Curvature
public import Prepared
public import KTrialStability
public import LowerProfileDensity

namespace SKSharp.Lower.Proofs

open Filter Topology SKUpper

private theorem trialScalarControl_mono {β : ℝ} {D : Trial} {J : SKSharp.Core β}
    {R r K K' v : ℝ} (h : SKSharp.TrialScalarControl D J R r K v) (hK : K ≤ K')
    (hR : 0 ≤ R) : SKSharp.TrialScalarControl D J R r K' v where
  parameter := h.parameter.trans (mul_le_mul_of_nonneg_right hK hR)
  multiplier_upper := fun q hq => by
    have := mul_le_mul_of_nonneg_right hK hR
    linarith [h.multiplier_upper q hq]
  multiplier_support := fun z hz =>
    (h.multiplier_support z hz).trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg r))
  curvature_core := fun z hz hc =>
    (h.curvature_core z hz hc).trans
      (mul_le_mul_of_nonneg_right hK (add_nonneg hR (abs_nonneg _)))
  weight_bounds := fun q hq => ⟨(h.weight_bounds q hq).1, (h.weight_bounds q hq).2.trans hK⟩

private theorem radius_nonneg' (n : ℕ) : 0 ≤ SKSharp.radius n := by
  unfold SKSharp.radius
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

private theorem key (P : SKSharp.Low.Parameters) : ∃ K₁ K₂ : ℝ,
    SKSharp.Low.Along P (fun X =>
      (∃ v : ℝ, 0 < v ∧ SKSharp.TrialScalarControl X.D P.J (X.r/X.b^3) X.r K₁ v) ∧
      ∀ a c : ℝ, P.J.a ≤ a → a ≤ c → c ≤ P.J.c →
        cdf X.D c - cdf X.D a ≤ K₂*(c-a)) := by
  obtain ⟨M, hM⟩ := SKSharp.shapeBound
  obtain ⟨K₁, v, -, hv, hTSC⟩ := SKSharp.trialScalarControl_eventually P.hβ P.J hM P.hA
  obtain ⟨k, K₂, hk, -, hsb⟩ := SKSharp.LowerDensity.signed_bounds P.hβ P.J
  obtain ⟨B, -, hpr⟩ := SKSharp.prepare P.hβ P.J hM P.hA
  refine ⟨K₁, K₂, ?_⟩
  unfold SKSharp.Low.Along
  filter_upwards [hTSC, hpr] with b hb hpb
  have hSb : Tendsto (fun n : ℕ => (SKSharp.radius n^4/b^10)/P.β) atTop (nhds 0) := by
    simpa using ((SKSharp.smallRadius.pow 4).div_const (b^10)).div_const P.β
  filter_upwards [hb, hpb, hSb.eventually_lt_const (mul_pos hk P.J.start)] with n hn hpn hsmall
  dsimp only at hn hpn
  intro X hXb hXn
  subst hXb
  subst hXn
  have hsD : X.D.s ≤ k * P.J.a := by
    rw [X.hs]
    exact hsmall.le
  have hT := hn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small
  have hd := (hpn X.D X.hN X.hβ X.hρ X.hs).1
  refine ⟨⟨v, hv, hT⟩, ?_⟩
  intro a c ha hac hc
  have hsa : X.D.s / k ≤ a := by
    rw [div_le_iff₀ hk]
    linarith [mul_le_mul_of_nonneg_left ha hk.le, mul_comm a k]
  have hJ : c ≤ P.J.q - SKSharp.radius X.n / X.b^3 := hc.trans hd.top
  obtain ⟨-, hcdf⟩ := hsb hd X.signs X.formula
  have h2 := hcdf a ⟨hsa, hac.trans hJ⟩ c ⟨hsa.trans hac, hJ⟩ hac
  exact h2.2

public theorem Stability : SKSharp.Low.StabilityStatement := by
  unfold SKSharp.Low.StabilityStatement SKSharp.Low.Large
  intro P
  obtain ⟨K₁, K₂, hA⟩ := key P
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (max K₁ K₂) one_lt_two
  refine ⟨C, fun K hK => ?_⟩
  have hpow : (2:ℝ)^C ≤ 2^K := pow_le_pow_right₀ one_le_two hK
  have h1 : K₁ ≤ 2^K := (le_max_left K₁ K₂).trans (hC.le.trans hpow)
  have h2 : K₂ ≤ 2^K := (le_max_right K₁ K₂).trans (hC.le.trans hpow)
  unfold SKSharp.Low.Along at hA ⊢
  filter_upwards [hA] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn
  obtain ⟨⟨v, hv, hT⟩, hc⟩ := hn X hXb hXn
  have hR : 0 ≤ X.r / X.b^3 :=
    div_nonneg (radius_nonneg' X.n) (pow_nonneg (zero_le_one.trans X.hb) 3)
  refine ⟨⟨v, hv, trialScalarControl_mono hT h1 hR⟩, fun a c ha hac hc' => ?_⟩
  exact (hc a c ha hac hc').trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hac))

end SKSharp.Lower.Proofs
