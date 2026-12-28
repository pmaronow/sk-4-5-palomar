module
public import ShortMixedCombComparison
public import ShortMixedStampedLinear

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow SKSharp.Heat.Placement

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {X O P : Type} {n : ℕ}

theorem gatedRun_sub (D : Trial) (hν : ∀ p,freeMeasure D {p}=0) (q : Level)
    (gs : List (ClockGate X)) (F G : CompactTree X → ℝ) (hF : Admissible F) (hG : Admissible G)
    (xs : List X) (T : CompactTree X) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    T.run w 0 xs (fun U => clockGateProduct (hardClockGate q) gs U*(F U-G U)) =
      T.run w 0 xs (fun U => clockGateProduct (hardClockGate q) gs U*F U) -
      T.run w 0 xs (fun U => clockGateProduct (hardClockGate q) gs U*G U) := by
  intro w
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  have hW := ofFree_continuous D.s hν
  have hF' := pairClockGate_admissible q gs hF
  have hG' := pairClockGate_admissible q gs hG
  obtain ⟨A,hA,hAb⟩ := hF'.bdd
  obtain ⟨B,_,hBb⟩ := hG'.bdd
  simp only [mul_sub]
  exact T.run_static_sub w (CompactWeights.ofFree_bounded D.s (freeMeasure D)) hA hW.1.measurable hW.2.measurable
    0 xs _ _ hF'.scalar_treeMeasurable hG'.scalar_treeMeasurable hAb hBb

theorem RightFrame.stampedValue_sub {xs : List X} (K : RightFrame X xs) (D : Trial)
    (hν : ∀ p,freeMeasure D {p}=0) (q : ClockLevel) (gs : List (ClockGate X))
    (F G : CompactTree X → ℝ) (hF : Admissible F) (hG : Admissible G) :
    K.stampedValue D q gs (fun T => F T-G T) =
     K.stampedValue D q gs F-K.stampedValue D q gs G := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  have h := ofFree_continuous D.s hν
  exact stampedRun_sub w (CompactWeights.ofFree_bounded D.s (freeMeasure D)) h.1.measurable h.2.measurable
    K.entrance K.slots K.tree _ K.vertex gs F G hF hG

def mixedOriginalResidual (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
    clockGateProduct (hardClockGate p) (mixedSplitGates i j) U *
      (mixedRowCharge D ht G a b i j {i,j} U - mixedProjectedCharge D ht G p a b i j M U))

def mixedAugmentedResidual (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a b c d : O) (i j : ℕ) (M : Finset (Name O))
    (K : RightFrame (Name O) (marks i++marks j)) : ℝ :=
  K.stampedValue D p (mixedSplitGates i j) (fun U =>
    mixedRowCharge D ht (augmentedMixedTest D G p c d) a b i j {i} U - mixedProjectedCharge D ht G p a b i j M U)

theorem mixedOriginalResidual_sub (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ q,freeMeasure D {q}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C)
    (p : Level) (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) (hT : T.orderedForks) :
    mixedOriginalResidual D ht G p a b i j M T =
      normalizedMixedRun D ht G a b i j {i,j} T p-mixedProjectedRun D ht G p p a b i j M T := by
  unfold mixedOriginalResidual
  rw [gatedRun_sub D hν p (mixedSplitGates i j) _ _
    (mixedRowCharge_admissible D clock ht G a b i j {i,j} hC hG)
    (mixedProjectedCharge_admissible D clock ht G p a b i j M hC hG)]
  rw [mixedRowCharge_run_eq_normalized D ht G a b i j {i,j} T hT p]
  have e := funext (guardedProjectedMixed_eq D ht G p p a b i j M)
  unfold mixedProjectedRun
  rw [e]

theorem mixedAugmentedResidual_sub (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ q,freeMeasure D {q}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (p : Level) (a b c d : O)
    (i j : ℕ) (M : Finset (Name O)) (K : RightFrame (Name O) (marks i++marks j)) :
    mixedAugmentedResidual D ht G p a b c d i j M K =
      K.stampedValue D p (mixedSplitGates i j) (mixedRowCharge D ht (augmentedMixedTest D G p c d) a b i j {i})-
      mixedProjectedRightValue D ht G p p a b i j M K := by
  unfold mixedAugmentedResidual
  exact K.stampedValue_sub D hν p (mixedSplitGates i j) _ _
    (mixedRowCharge_admissible D clock ht (augmentedMixedTest D G p c d) a b i j {i}
      (mul_nonneg hC (by norm_num)) (augmentedMixedTest_bound D G p c d hC hG))
    (mixedProjectedCharge_admissible D clock ht G p a b i j M hC hG)

theorem mixedComparison_scaled (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ q,freeMeasure D {q}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (p : Level)
    (a b c d : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) (hT : T.orderedForks)
    (K : RightFrame (Name O) (marks i++marks j))
    (hProject : mixedProjectedRightValue D ht G p p a b i j M K=
      mixedProjectedRun D ht G p p a b i j M T) (α : ℝ) :
    α^2/8 * normalizedMixedRun D ht G a b i j {i,j} T p =
      (α^2/(4*scalarSpeed D)) * linearResponseSecondRight D ht (augmentedMixedTest D G p c d) a b i j K p+
      α^2/8 * (mixedOriginalResidual D ht G p a b i j M T-mixedAugmentedResidual D ht G p a b c d i j M K) := by
  rw [mixedOriginalResidual_sub D clock ht hν G hC hG p a b i j M T hT,
    mixedAugmentedResidual_sub D clock ht hν G hC hG p a b c d i j M K,hProject,linearResponseSecondRight]
  have hd := clock.2.2.1.ne'
  field_simp [hd]
  ring

theorem gatedProductRun_eq_normalizedMixedRun (D : Trial) [Fintype O] (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b)
    (i j : ℕ) (hij : i≠j) (T : CompactTree (Name O)) (hT : T.orderedForks) (hL : T.labels=(active ∅).val) (q : Level) :
    gatedProductRun D hρ.1 (ofTrial D hn hρ clock) G (pair a b) {i,j} q (mixedSplitGates i j) T (marks i++marks j)=
      normalizedMixedRun D hρ.1 G a b i j {i,j} T q := by
  unfold gatedProductRun normalizedMixedRun
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 (marks i++marks j) hT
  intro U hU
  let V : CompactTree (Name O) := .leaf ((↑(marks (O:=O) i) : Multiset (Name O))+T.labels)
  have hV := markedTree_insert_labels T V hL rfl
  have hUL := markedTree_insert_second_labels V U hij hV (by
    rw [hU.2.2.1]
    change ((Multiset.ofList (marks (O:=O) i++marks (O:=O) j))+T.labels) =
      (↑(marks (O:=O) j) : Multiset (Name O))+((↑(marks (O:=O) i) : Multiset (Name O))+T.labels)
    rw [show (Multiset.ofList (marks (O:=O) i++marks (O:=O) j)) =
      (↑(marks (O:=O) i) : Multiset (Name O))+(↑(marks (O:=O) j) : Multiset (Name O)) from rfl]
    ac_rfl)
  rw [projectedScalarFactor_actual D hn hN hρ clock a b hab i j hij U hU.1 hUL]
  rfl

end
end SKSharp.Heat.Sites
