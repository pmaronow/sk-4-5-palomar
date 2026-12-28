module
public import SX.Short.Statements.OrderedTotal

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem listAbs_add_le' {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {f g : T → ℝ} (hf : Integrable f χ) (hg : Integrable g χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => f z + g z) ≤
      SKSharp.UpperFlank.listAbs χ f + SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem cost_add' {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) {F G : SKSharp.ShortOrderedZ → ℝ} {c₁ c₂ : ℝ}
    (hF : d.Cost F c₁) (hG : d.Cost G c₂) :
    d.Cost (fun z => F z + G z) (c₁ + c₂) := by
  unfold SKSharp.ShortOrderedData.Cost at hF hG ⊢
  exact ⟨hF.1.add hG.1, (listAbs_add_le' hF.1 hG.1).trans (add_le_add hF.2 hG.2)⟩

private theorem cost_sub' {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) {F G : SKSharp.ShortOrderedZ → ℝ} {c₁ c₂ : ℝ}
    (hF : d.Cost F c₁) (hG : d.Cost G c₂) :
    d.Cost (fun z => F z - G z) (c₁ + c₂) := by
  unfold SKSharp.ShortOrderedData.Cost at hF hG ⊢
  exact ⟨hF.1.sub hG.1, (SKSharp.UpperFlank.listAbs_sub hF.1 hG.1).trans (add_le_add hF.2 hG.2)⟩

private theorem cost_congr' {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) {F G : SKSharp.ShortOrderedZ → ℝ} {c c' : ℝ}
    (h : d.Cost F c) (hc : c ≤ c') (hFG : ∀ z, F z = G z) : d.Cost G c' := by
  unfold SKSharp.ShortOrderedData.Cost at h ⊢
  have hGF : G = F := funext fun z => (hFG z).symm
  subst hGF
  exact ⟨h.1, h.2.trans hc⟩

public theorem ShortOrderedCombine : SKSharp.ShortOrderedCombineStatement := by
  unfold SKSharp.ShortOrderedCombineStatement
  intro s n d k _hgood hzero hgate hR5 hhigh hrest hcorr hmov

  have hfin := cost_sub' d (cost_add' d (cost_add' d (cost_add' d (cost_add' d
      (cost_add' d hzero (cost_sub' d (hgate false) (hgate true)))
      (cost_sub' d (hR5 false) (hR5 true))) hhigh)
      (cost_sub' d (hrest false) (hrest true)))
      (cost_sub' d (hcorr false) (hcorr true))) hmov
  refine cost_congr' d hfin (le_of_eq (by ring)) ?_
  intro z
  simp only [SKSharp.ShortOrderedData.total, SKSharp.ShortOrderedData.zero,
    SKSharp.ShortOrderedData.R, SKSharp.ShortOrderedData.gate, SKSharp.ShortOrderedData.high,
    SKSharp.ShortOrderedData.rest, SKSharp.ShortOrderedData.correction,
    SKSharp.ShortOrderedData.moving, SKSharp.ShortOrderedData.X, SKSharp.ShortOrderedData.y,
    SKSharp.ShortOrderedData.time, SKSharp.ShortOrderedData.G, SKSharp.shortOrderedDiff,
    SKSharp.shortOrderedEnd, SKSharp.shortTieSignedRemainder, SKSharp.shortTieRemainder,
    Bool.false_eq_true, ↓reduceIte]
  ring

end SKSharp.Short.Proofs
