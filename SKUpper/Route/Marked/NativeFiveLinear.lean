module
public import SKUpper.Route.Marked.NativeFiveIntegration

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked

structure NativePayIntegrable {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (F : AddressedAppend H → ℝ) : Prop where
  oldFresh : ∀ i, Integrable (fun a => F (A.oldFresh i a)) (addressRankMeasure D H.skeleton)
  separate : Integrable (fun z => F (A.separate z.1 z.2))
    ((addressRankMeasure D H.skeleton).prod (addressRankMeasure D H.skeleton))
  same : Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2 * F (A.same a)) (addressRankMeasure D H.skeleton)
  future : Integrable (fun z => if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2
      then F (A.branch z.1 z.2) else 0) ((addressRankMeasure D H.skeleton).prod (freeRanks D.s))

private theorem old_sub {k : ℕ} {H : HistoryTree k} {D : Trial} (A : AddressedSource D H)
    (F G : AddressedAppend H → ℝ) (i l : Fin k) :
    (if h : i ≠ l then F (A.oldPair i l h) - G (A.oldPair i l h) else 0) =
      (if h : i ≠ l then F (A.oldPair i l h) else 0) -
      (if h : i ≠ l then G (A.oldPair i l h) else 0) := by by_cases h : i ≠ l <;> simp [h]

private theorem masked_sub (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0) := by
  by_cases h : p <;> simp [h]

theorem nativeFiveSum_sub {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (F G : AddressedAppend H → ℝ)
    (hf : NativePayIntegrable A F) (hg : NativePayIntegrable A G) :
    nativeFiveSum D A (fun B => F B - G B) = nativeFiveSum D A F - nativeFiveSum D A G := by
  simp only [nativeFiveSum,old_sub,Finset.sum_sub_distrib,mul_sub,masked_sub,
    integral_sub (hf.oldFresh _) (hg.oldFresh _),integral_sub hf.separate hg.separate,
    integral_sub hf.same hg.same,integral_sub hf.future hg.future]
  ring

theorem nativeFiveSum_mul {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (F : AddressedAppend H → ℝ) (c : ℝ) :
    nativeFiveSum D A (fun B => c*F B) = c*nativeFiveSum D A F := by
  have ho (i l) : (if h : i ≠ l then c * F (A.oldPair i l h) else 0) =
      c*(if h : i ≠ l then F (A.oldPair i l h) else 0) := by by_cases h : i ≠ l <;> simp [h]
  have hj (p : Prop) [Decidable p] (a : ℝ) : (if p then c*a else 0) = c*(if p then a else 0) := by
    by_cases h : p <;> simp [h]
  have hs (a) : cdf D (choiceAddress D H.skeleton a).2*(c*F (A.same a)) =
      c*(cdf D (choiceAddress D H.skeleton a).2*F (A.same a)) := by ring
  simp only [nativeFiveSum,ho,hj,hs,integral_const_mul,← Finset.mul_sum]
  ring

end SKUpper.Route.MarkedHeat
