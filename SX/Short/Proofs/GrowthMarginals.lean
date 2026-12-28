module
public import SX.Short.Statements.GrowthBlocks
import EnergyThermalSpineSlot
import EnergyThermalSideInput
import EnergyPairProjection

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

public theorem GrowthMarginals : SKSharp.GrowthMarginalsStatement := by
  intro hS hJ p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N R hR => ?_
  obtain ⟨⟨hsc, -⟩, -⟩ := hR
  obtain ⟨hN2, hDN, -, -, -, -, -, -, -, -, -, -, -, -, hWeak, hVMT, -, -, -⟩ := hsc
  have hN : 2 ≤ R.D.N := by rw [hDN]; exact hN2
  intro w z hz i a
  have hρ : 0 < R.D.ρ := w.ht.1
  obtain ⟨G, hG⟩ : ∃ G : SKSharp.JointTest w.h R.D.N, ∀ t, G t = |w.charge z i t / R.W|^a :=
    ⟨fun t => |w.charge z i t / R.W|^a, fun t => rfl⟩
  have hfun : (fun t => |w.charge z i t / R.W|^a) = G := funext fun t => (hG t).symm
  have hIgn : SKSharp.Heat.Sites.IgnoresMovingPair (D := R.D) G (none, false) (none, true) := by
    intro t t' h
    rw [hG, hG]
    unfold GrowthInput.charge
    rw [h (some i, false) (by simp) (by simp), h (some i, true) (by simp) (by simp)]
  have hsp := hS R.D w.ht hN hWeak hVMT w.h (w.times z) hz G hIgn
  dsimp only at hsp
  obtain ⟨-, hY, -⟩ := hsp
  have hJ' := hJ R.D w.h (w.times z) hz
  dsimp only at hJ'
  obtain ⟨-, hc⟩ := hJ'
  obtain ⟨c, -, -, hch⟩ := hc i
  have hH : (fun ω => SKSharp.jointSideAverage R.D (w.times z) G ω) =ᵐ[SKSharp.Path.law R.D]
      SKSharp.Heat.Sites.pairProjection R.D (w.times z).2 ((w.times z).1 i) R.W a := by
    filter_upwards [c.charge_marginal R.D hN hρ R.W a] with ω hω
    refine Eq.trans ?_ hω
    dsimp only [SKSharp.jointSideAverage]
    apply integral_congr_ae
    filter_upwards with y
    rw [hG]
    simp only [GrowthInput.charge, hch]
  rw [hfun]
  refine hY.trans ?_
  exact (integral_congr_ae hH).trans
    ((integral_congr_ae (SKSharp.Energy.pairProjection_eq_cut R.D hN hρ
        (w.times z).2 ((w.times z).1 i) R.W a)).trans
      ((integral_condExp (SKSharp.Path.pastLe hN hρ _)).trans
        (SKSharp.Energy.sidePair_integral_eq_replicaMoment R.D hN hρ ((w.times z).1 i) R.W a)))

end SKSharp.Short.Proofs
