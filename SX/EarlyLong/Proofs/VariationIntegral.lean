module
public import SX.EarlyLong.Statements.Variation
public import HeatCubicRunTransfer
public import HeatCubicSlotSum
public import HeatCubicSlotCharge
public import PlacementInnerSlots
public import PlacementProduct

namespace SKSharp.EarlyLong.Proofs

open Set
open SKSharp.Heat.Placement

public theorem VariationIntegral : SKSharp.EL.VariationIntegralStatement := by
  unfold SKSharp.EL.VariationIntegralStatement
  intro ν _ L F G b hb hF hG hG0 hFb
  unfold SKSharp.EL.VBound
  have hA : ∀ σ q, |F σ q| ≤ b * G σ := by
    intro σ q
    obtain ⟨h, -⟩ := hFb σ
    exact h q (mem_univ q)
  have hbG : Regular (fun σ => b * G σ) := by
    obtain ⟨C, hC, hB⟩ := hG.bound
    exact ⟨hG.meas.const_mul b, b * C, mul_nonneg hb hC, fun σ => by
      show ‖b * G σ‖ ≤ b * C
      rw [norm_mul, Real.norm_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (hB σ) hb⟩
  have hfac : integrateSlots ν (fun σ => b * G σ) L id = b * integrateSlots ν G L id :=
    integrateSlots_factor ν L (fun _ => b) G (fun _ _ _ _ => rfl) id
  refine ⟨fun q _ => ?_, ?_⟩
  · have h1 := integrateSlots_abs_le (ν := ν) (hF q) L id
    have h2 := integrateSlots_mono ν L (fun τ => |F τ q|) (fun τ => b * G τ)
      (fun τ => abs_nonneg _) hbG (fun τ => hA τ q) id
    exact h1.trans (h2.trans hfac.le)
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, ⟨u, hu, -⟩⟩
    have hpt : ∀ σ, ∑ i ∈ Finset.range n, |F σ (u (i + 1)) - F σ (u i)| ≤ b * G σ := by
      intro σ
      obtain ⟨-, h2⟩ := hFb σ
      have h1 := eVariationOn.sum_le (f := F σ) (s := univ) (n := n) hu (fun _ => mem_univ _)
      have h3 : ∑ i ∈ Finset.range n, edist (F σ (u (i + 1))) (F σ (u i))
          = ENNReal.ofReal (∑ i ∈ Finset.range n, |F σ (u (i + 1)) - F σ (u i)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]
        · intro i _
          exact abs_nonneg _
      rw [h3] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (hG0 σ))).mp (h1.trans h2)
    have hreal : ∑ i ∈ Finset.range n,
        |integrateSlots ν (fun σ => F σ (u (i + 1))) L id - integrateSlots ν (fun σ => F σ (u i)) L id|
        ≤ b * integrateSlots ν G L id := by
      calc ∑ i ∈ Finset.range n,
            |integrateSlots ν (fun σ => F σ (u (i + 1))) L id - integrateSlots ν (fun σ => F σ (u i)) L id|
          ≤ ∑ i ∈ Finset.range n,
            integrateSlots ν (fun τ => |F τ (u (i + 1)) - F τ (u i)|) L id :=
            Finset.sum_le_sum fun i _ =>
              integrateSlots_abs_difference ν L (fun σ => F σ (u (i + 1))) (fun σ => F σ (u i))
                (hF (u (i + 1))) (hF (u i)) id
        _ = integrateSlots ν (fun τ => ∑ i ∈ Finset.range n, |F τ (u (i + 1)) - F τ (u i)|) L id :=
            (integrateSlots_finsetSum ν L (Finset.range n)
              (fun i τ => |F τ (u (i + 1)) - F τ (u i)|)
              (fun i _ => regular_abs (regular_sub (hF (u (i + 1))) (hF (u i)))) id).symm
        _ ≤ integrateSlots ν (fun τ => b * G τ) L id :=
            integrateSlots_mono ν L (fun τ => ∑ i ∈ Finset.range n, |F τ (u (i + 1)) - F τ (u i)|)
              (fun τ => b * G τ) (fun τ => Finset.sum_nonneg fun i _ => abs_nonneg _) hbG hpt id
        _ = b * integrateSlots ν G L id := hfac
    have hsumE : ∑ i ∈ Finset.range n,
        edist (integrateSlots ν (fun σ => F σ (u (i + 1))) L id) (integrateSlots ν (fun σ => F σ (u i)) L id)
        = ENNReal.ofReal (∑ i ∈ Finset.range n,
            |integrateSlots ν (fun σ => F σ (u (i + 1))) L id - integrateSlots ν (fun σ => F σ (u i)) L id|) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]
      · intro i _
        exact abs_nonneg _
    exact (le_of_eq hsumE).trans (ENNReal.ofReal_le_ofReal hreal)

end SKSharp.EarlyLong.Proofs
