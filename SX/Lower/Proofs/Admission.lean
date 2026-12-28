module
public import SX.Lower.Statements.Start
public import ExactOrder
public import Lower
public import Curvature
public import Prepared
public import WeakClockSignedControl

namespace SKSharp.Lower.Proofs

open Filter Topology

public theorem Admission : SKSharp.Low.AdmissionStatement := by
  unfold SKSharp.Low.AdmissionStatement
  intro P
  obtain ⟨M, hM⟩ := SKSharp.shapeBound
  obtain ⟨B, _hB, hprep⟩ := SKSharp.prepare P.hβ P.J hM P.hA
  obtain ⟨H, _hH, hsu⟩ := SKSharp.WeakClock.signed_uniform P.hβ P.J
  have hsu' := hsu P.A
  have hsmall : ∀ᶠ n : ℕ in atTop, SKSharp.radius n < 1 :=
    SKSharp.smallRadius.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [hprep, eventually_ge_atTop (1:ℝ)] with b hpb hb
  filter_upwards [hpb, hsu', hsmall, eventually_ge_atTop (2:ℕ)] with n hpn hsn hlt hn2
  dsimp only
  refine ⟨hb, hn2, ?_⟩
  intro D hN hβD hρ hs v hf hD
  have hr : 0 < SKSharp.radius n := SKSharp.radius_pos (by omega)
  have hb3 : (1:ℝ) ≤ b^3 := one_le_pow₀ hb
  have hR0 : 0 ≤ SKSharp.radius n / b^3 := div_nonneg hr.le (pow_nonneg (by linarith) 3)
  have hRle : SKSharp.radius n / b^3 ≤ SKSharp.radius n := div_le_self hr.le hb3
  have hdefA : SKUpper.defect D ≤ P.A * SKSharp.radius n ^ 2 :=
    hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRle 2) P.hA.le)
  obtain ⟨hdes, -⟩ := hpn D hN hβD hρ hs
  obtain ⟨hcl, -, hmt, -⟩ := hsn b hb hdes hf hN hρ hs hRle hdefA
  refine ⟨⟨?_, ?_⟩, hcl, hmt⟩
  · rw [hρ]
    exact pow_pos hr 2
  · rw [hρ]
    nlinarith [mul_pos hr (sub_pos.mpr hlt)]

end SKSharp.Lower.Proofs
