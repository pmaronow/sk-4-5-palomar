module
public import SKUpper.Route.Marked.NativeFiveLinear

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked

private theorem masked_sum {ι : Type} [Fintype ι] (p : Prop) [Decidable p] (a : ι → ℝ) :
    (if p then ∑ i, a i else 0) = ∑ i, if p then a i else 0 := by by_cases h : p <;> simp [h]

theorem NativePayIntegrable.siteSum {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    {n : ℕ} (F : Fin n → AddressedAppend H → ℝ) (h : ∀ i, NativePayIntegrable A (F i)) :
    NativePayIntegrable A (fun B => ∑ i, F i B) := by
  constructor
  · exact fun l => integrable_finsetSum _ fun i _ => (h i).oldFresh l
  · exact integrable_finsetSum _ fun i _ => (h i).separate
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => (h i).same
  · simp only [masked_sum]
    exact integrable_finsetSum _ fun i _ => (h i).future

theorem NativePayIntegrable.const_mul {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    {F : AddressedAppend H → ℝ} (h : NativePayIntegrable A F) (c : ℝ) :
    NativePayIntegrable A (fun B => c*F B) := by
  constructor
  · exact fun l => (h.oldFresh l).const_mul c
  · exact h.separate.const_mul c
  · convert h.same.const_mul c using 1
    funext a
    ring
  · apply (h.future.const_mul c).congr
    filter_upwards with p
    by_cases e : (choiceAddress D H.skeleton p.1).2 < freeQuantile D p.2 <;> simp [e]

theorem nativeFiveSum_siteSum {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    {n : ℕ} (F : Fin n → AddressedAppend H → ℝ) (h : ∀ i, NativePayIntegrable A (F i)) :
    nativeFiveSum D A (fun B => ∑ i, F i B) = ∑ i, nativeFiveSum D A (F i) := by
  have hold (i l : Fin k) :
      (if ne : i ≠ l then ∑ b, F b (A.oldPair i l ne) else 0) =
        ∑ b, (if ne : i ≠ l then F b (A.oldPair i l ne) else 0) := by by_cases e : i ≠ l <;> simp [e]
  have commute (Y : Fin k → Fin k → Fin n → ℝ) :
      (∑ i, ∑ l, ∑ b, Y i l b) = ∑ b, ∑ i, ∑ l, Y i l b := by
    simp_rw [show ∀ i, (∑ l, ∑ b, Y i l b) = ∑ b, ∑ l, Y i l b from fun i => Finset.sum_comm]
    exact Finset.sum_comm
  have fresh (Y : Fin k → Fin n → ℝ) : (∑ l, ∑ b, Y l b) = ∑ b, ∑ l, Y l b := Finset.sum_comm
  simp only [nativeFiveSum,hold,masked_sum,Finset.mul_sum,integral_finsetSum _ (fun i _ => (h i).oldFresh _),
    integral_finsetSum _ (fun i _ => (h i).separate),integral_finsetSum _ (fun i _ => (h i).same),
    integral_finsetSum _ (fun i _ => (h i).future),Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [commute,fresh]
end SKUpper.Route.MarkedHeat
