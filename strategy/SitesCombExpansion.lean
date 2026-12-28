module
public import SitesCombPartition

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section
open CompactShape CompactRow MarkedNames Cavity Thermal

variable {n : ℕ} {O : Type} [Fintype O]

set_option maxHeartbeats 1700000 in
theorem comb_polynomial_split (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (a b : O) (G : (O → Configuration D.N) → ℝ) (T : CompactTree (Name O))
    (ho : T.orderedForks) (hNames : T.labels=(active (O:=O) ∅).val)
    {p : Level} (hp₀ : 0 < p) (hp₁ : p < 1) (pool : Labels) {r : ℕ} (hr : 3 ≤ r) :
    let Q := ofTrial D hn hρ clock
    polynomial D hρ.1 Q G a b T pool r =
      combBaseResponse D hρ.1 Q a b G T+
      (combLinear D hρ.1 Q a b G T p pool+combLinearTie D hρ.1 Q a b G T p pool)+
      (combZeroCurrent D hρ.1 Q a b G T p pool+combOneCurrent D hρ.1 Q a b G T p pool+
        combTwoCurrent D hρ.1 Q a b G T p pool)+
      combCubic D hρ.1 Q a b G T pool+combHigherResponse D hρ.1 Q a b G T pool r := by
  intro Q
  change (∑ k ∈ Finset.range (r+1),combTaylorTerm D hρ.1 Q a b G T pool k) = _
  rw [show r+1=4+(r-3) by omega,Finset.sum_range_add]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  rw [combTaylor_zero,combTaylor_one,combTaylor_two D a b G T p pool hn hN hρ clock hν ho hNames hp₀ hp₁]
  rfl

def combRestorationResidual (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
    (a b : O) (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (pool : Labels) (r : ℕ) :=
  original Q D.profile.val (timesOverlap G a b) T-polynomial D ht Q G' a b T pool r

set_option maxHeartbeats 2100000 in
theorem comb_physical_expansion (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (a b : O) (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (G' : (O → Configuration D.N) → ℝ) (hG : Casts D hN G G') (hi : Invariant G)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hNames : T.labels=(emptyNames O).val)
    (hs : ∀ q ∈ T.forkNodes,q ∈ freeSupport D) (hLive : T.occupied)
    {p : Level} (hp₀ : 0 < p) (hp₁ : p < 1) (pool : Labels) {r : ℕ} (hr : 3 ≤ r) (hCard : pool.card=r+1) :
    let Q := ofTrial D hn hρ clock
    let E := combRestorationResidual D hρ.1 Q a b G G' T pool r
    (T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
      (fun w => G' (old w)*overlap D.N (w (.inl a)) (w (.inl b))) =
      combBaseResponse D hρ.1 Q a b G' T+
      (combLinear D hρ.1 Q a b G' T p pool+combLinearTie D hρ.1 Q a b G' T p pool)+
      (combZeroCurrent D hρ.1 Q a b G' T p pool+combOneCurrent D hρ.1 Q a b G' T p pool+
        combTwoCurrent D hρ.1 Q a b G' T p pool)+
      combCubic D hρ.1 Q a b G' T pool+combHigherResponse D hρ.1 Q a b G' T pool r+E) ∧
    |E| ≤ expansionFactor (scalarSpeed D) r T.leafCount * (∑ i ∈ pool,singlePrice D Q F T i (r+1))+
      siteBudget Q (freeMeasure D) r T.size (siteError Q D.profile.val F G T) := by
  intro Q E
  have hCast : Casts D hN (timesOverlap G a b) (timesOverlap G' a b) := by
    intro w
    unfold timesOverlap
    rw [Function.comp_apply,Function.comp_apply,overlap_cast,hG w]
  have hNamed := original_named D hn hρ clock hN _ _ hCast T ho
  have hSplit := comb_polynomial_split D hn hN hρ clock hν a b G' T ho hNames hp₀ hp₁ pool hr
  refine ⟨?_,product_expansion D hn hρ clock hN hν a b F G G' hG hi T hNames ho hs hLive pool r hCard⟩
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun w => timesOverlap G' a b (old w)) = _
  rw [← hNamed,← hSplit]
  change original Q D.profile.val (timesOverlap G a b) T =
    polynomial D hρ.1 Q G' a b T pool r + (original Q D.profile.val (timesOverlap G a b) T-
      polynomial D hρ.1 Q G' a b T pool r)
  ring

end
end SKSharp.Heat.Sites
