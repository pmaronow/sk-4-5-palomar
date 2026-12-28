module
public import SX.Errors.Statements.Restoration

public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactShape Heat.Spine Heat.CompactRow Heat.Sites Heat.MarkedNames Cavity

theorem errSingleDomination : ErrSingleDominationStatement := by
  intro D n hn ht hc hν O _ T hl ho hL j i k A H M _ hH Q
  let G : Option (Fin j) → (O → Configuration n) → ℝ
    | none => fun _ => |(1:ℝ)|
    | some r => fun z => |M r z|
  refine (Q.jointWeight_dom D.profile.val D.profile.property hν (fun z => |H z|) G
    (fun _ => A) (fun _ => abs_nonneg _) (fun z => ?_) {i} (singlePower i k) T hl ho hL).trans_eq ?_
  · rw [← Finset.mul_sum, Fintype.sum_option]
    simpa only [G, abs_one] using hH z
  rw [← Finset.mul_sum, Fintype.sum_option]
  rfl

theorem errSinglePrice_of_parts (hm : ErrMonomialStatement)
    (hd : ErrSingleDominationStatement) : ErrSinglePriceStatement := by
  intro D n hn ht hc hν O _ T hl ho hL j i k a b u w _ Q F
  let M := fun r => localOldRestPower Q (u r) (w r) j (a r) (b r)
  have h : ∀ z, |F z| ≤ 1 * (1 + ∑ r, |M r z|) := by
    intro z
    rw [one_mul]
    apply (hm j (fun r => (overlap n (z (a r)) (z (b r)) - Q.center (u r))/w r)).trans
    exact add_le_add le_rfl (Finset.sum_le_sum fun r _ => le_abs_self (M r z))
  simpa only [one_mul] using hd D n hn ht hc hν O T hl ho hL j i k 1 F M zero_le_one h

theorem errOriginalSquare_of_parts (hr : ErrProductRestrictionStatement) :
    ErrOriginalSquareStatement := by
  intro n Q μ O _ T G B hB
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let P := spinLaw Q.physicalModel μ Q.floor t (mapClocks id t (CompactShape.clip 0 t q))
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let f (σ : Outcome (Configuration (n+1)) t) := G (old (readName t σ))
  have hf : Integrable f P := Integrable.of_finite
  have h := (hr _ P f B hf.aestronglyMeasurable Integrable.of_finite hB).2.2 univ MeasurableSet.univ
  change (∫ σ, |f σ| ∂P) ≤ _
  simpa only [Measure.restrict_univ, probReal_univ, mul_one] using h

theorem errUnscaledSite_of_parts (hs : ErrSiteSplitStatement)
    (ho : ErrOriginalSquareStatement) : ErrUnscaledSiteStatement := by
  intro n Q μ O _ T F G B E hB hE
  rw [hs n Q μ O T F G]
  exact add_le_add (ho n Q μ O T (fun z => G z - F (SKRow.restConfiguration ∘ z)) E hE)
    (mul_le_mul_of_nonneg_left (ho n Q μ O T G B hB) (div_nonneg Q.alpha_pos.le (by positivity)))

theorem errRestoration_of_parts (hm : ErrMonomialStatement)
    (hs : ErrSiteSplitStatement) (hr : ErrProductRestrictionStatement) :
    ErrRestorationTestStatement :=
  ⟨errSinglePrice_of_parts hm errSingleDomination,
    errUnscaledSite_of_parts hs (errOriginalSquare_of_parts hr)⟩

end
end SKSharp
