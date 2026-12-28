module
public import SX.Mid.Statements.Width

namespace SKSharp.Mid.Proofs

private lemma envelope_le_mul_rpow {R L : ℝ} (hR : 0 ≤ R) (hL : 1 ≤ L) :
    R ≤ R * L ^ R :=
  le_mul_of_one_le_right hR (Real.one_le_rpow hL hR)

public theorem Envelope : SKSharp.MidEnvelopeStatement := by
  intro C d a t k hC hd ha ht hk
  refine ⟨max (max C a) (max (max d k) (max t (d * C))), ?_, ?_⟩
  · exact le_trans hC (le_trans (le_max_left C a) (le_max_left _ _))
  · intro R hR
    have hR' : max (max C a) (max (max d k) (max t (d * C))) ≤ R := hR
    simp only [max_le_iff] at hR'
    obtain ⟨⟨hCR, haR⟩, ⟨⟨hdR, hkR⟩, htR, hdCR⟩⟩ := hR'
    refine ⟨haR, ?_⟩
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have hR0 : 0 ≤ R := by linarith
    have hLk : L ^ k ≤ L ^ R := Real.rpow_le_rpow_of_exponent_le hL hkR
    have hLd : L ^ d ≤ L ^ R := Real.rpow_le_rpow_of_exponent_le hL hdR
    have hLk0 : 0 ≤ L ^ k := Real.rpow_nonneg hL0 k
    have hLd0 : 0 ≤ L ^ d := Real.rpow_nonneg hL0 d
    have hRL : R ≤ R * L ^ R := envelope_le_mul_rpow hR0 hL
    refine ⟨le_trans hCR hRL, ?_, ?_⟩
    · exact le_trans (mul_le_mul htR hLk hLk0 hR0) le_rfl
    · exact mul_le_mul hdCR hLd hLd0 hR0

end SKSharp.Mid.Proofs
