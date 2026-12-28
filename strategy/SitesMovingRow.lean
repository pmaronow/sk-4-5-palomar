module
public import WeakClock
public import SitesMoving
public import SitesTaylor

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

theorem run_support (D : Trial) (T : CompactTree (Name O))
    (ho : T.orderedForks) (hs : ∀ q ∈ T.forkNodes, q ∈ freeSupport D)
    (A : Labels) (f g : CompactTree (Name O) → ℝ)
    (ht : T.labels = (emptyNames O).val)
    (he : ∀ U, U.orderedForks → U.labels = (active (O := O) A).val →
      (∀ q ∈ U.forkNodes, q ∈ freeSupport D) → f U = g U) :
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    T.run v 0 (tags marks A) f = T.run v 0 (tags marks A) g := by
  intro v
  let J := (freeSupport D)ᶜ
  have hJ : v.free J = 0 := Measure.support_mem_ae (μ := freeMeasure D)
  apply CompactTree.run_congr_support v J hJ 0 _ T ho
  intro U hU
  refine he U hU.1 ?_ ?_
  · rw [hU.2.2.1,ht]
    exact tags_labels A
  · intro q hq
    by_contra h
    have hq' := (CompactTree.mem_windowForks J q U).2 ⟨h,hq⟩
    rw [hU.2.1] at hq'
    exact h (hs q ((CompactTree.mem_windowForks _ _ _).1 hq').2)

theorem restoredCoefficient_eq_product (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val) (ho : T.orderedForks)
    (hs : ∀ q ∈ T.forkNodes, q ∈ freeSupport D) (A : Labels) :
    let Q := ofTrial D hn hρ clock
    restoredCoefficient Q D.profile.val (.ofFree D.s (freeMeasure D)) G L T A =
      (Q.alpha/2)^A.card * productResponse D hρ.1 Q G' L T A := by
  intro Q
  unfold restoredCoefficient productResponse
  rw [← run_mul]
  apply run_support D T ho hs _ _ _ ht
  intro U hU hA hS
  rw [restored_product D hn hρ clock hN G G' hG A U hU hA hS]
  ring

def polynomial (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (T : CompactTree (Name O))
    (pool : Labels) (r : ℕ) :=
  taylor pool r (fun A => (Q.alpha/2)^A.card * productResponse D ht Q G (pair a b) T A)

theorem product_row (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0) (a b : O)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (G' : (O → Configuration D.N) → ℝ) (hG : Casts D hN G G')
    (hi : Invariant G) (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val)
    (ho : T.orderedForks) (hs : ∀ q ∈ T.forkNodes, q ∈ freeSupport D)
    (pool : Labels) (r : ℕ) (hr : r ≤ pool.card) :
    let Q := ofTrial D hn hρ clock
    let μ := D.profile.val
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    |original Q μ (timesOverlap G a b) T - polynomial D hρ.1 Q G' a b T pool r| ≤
      |Q.W μ F (pair a b) true ∅ ∅ T - taylor pool r (Q.coefficient μ v F (pair a b) T)| +
        siteBudget Q (freeMeasure D) r T.size (siteError Q μ F G T) := by
  intro Q μ v
  have h := restore_row D hn hρ clock hN hν a b F G hi T ht ho pool r hr
  have he : restoredCoefficient Q μ v G (pair a b) T =
      (fun A => (Q.alpha/2)^A.card * productResponse D hρ.1 Q G' (pair a b) T A) :=
    funext (restoredCoefficient_eq_product D hn hρ clock hN G G' hG (pair a b) T ht ho hs)
  unfold polynomial
  rw [← he]
  exact h

end
end SKSharp.Heat.Sites
