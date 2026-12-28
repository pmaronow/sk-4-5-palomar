module
public import SX.Errors.Statements.Current

namespace SKSharp.Errors.Proofs

open Heat Heat.Sites Heat.MarkedNames Heat.CompactTree Cavity Scalar
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

set_option maxHeartbeats 800000

private theorem subtract_core {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ w, ‖G w‖ ≤ C) (T : CompactTree (Name O)) (hT : T.orderedForks) (p : Level)
    (I : ℝ) (i l : ℕ) :
    combGateResponse D ht Q a b G T p i l true true -
        I * twiceScalarRun D Q p T (pair a b) i l =
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U *
            (productMoment D ht G {i,l} U - I))) := by
  have _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hScl := scalar_admissible Q D.profile.val (pair a b) (fun z => (pair_abs a b z).le) {i,l}
  have hf := clippedProductMoment_admissible D ht D.profile.val G hC hG {i,l}
  have h₁ : SKSharp.Heat.Sites.Admissible (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
        (scalarFactor Q D.profile.val (pair a b) {i,l} U *
          clippedProductMoment D ht D.profile.val G {i,l} U)) :=
    pairClockGate_admissible p _ (hScl.mul hf)
  have h₂ : SKSharp.Heat.Sites.Admissible (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
        (scalarFactor Q D.profile.val (pair a b) {i,l} U * I)) :=
    pairClockGate_admissible p _ (hScl.mul (SKSharp.Heat.Sites.Admissible.scalar_const I))
  have e1 : combGateResponse D ht Q a b G T p i l true true =
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U *
            clippedProductMoment D ht D.profile.val G {i,l} U)) :=
    gatedProductRun_clipped D ht Q G (pair a b) {i,l} p
      [pairClockGate i true, pairClockGate l true] T hT (marks i ++ marks l)
  have hPred : I * twiceScalarRun D Q p T (pair a b) i l =
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * I)) := by
    unfold twiceScalarRun
    rw [← run_mul]
    congr 1
    funext U
    ring
  have hsub : T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * clippedProductMoment D ht D.profile.val G {i,l} U) -
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * I)) =
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * clippedProductMoment D ht D.profile.val G {i,l} U)) -
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * I)) :=
    h₁.run_sub h₂ D.s (freeMeasure D) 0 (marks i ++ marks l) T
  have hcongr : T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * clippedProductMoment D ht D.profile.val G {i,l} U) -
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U * I)) =
      T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks l) (fun U =>
        clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate l true] U *
          (scalarFactor Q D.profile.val (pair a b) {i,l} U *
            (productMoment D ht G {i,l} U - I))) := by
    apply run_congr (keep := fun _ => False) _ (fun _ _ => id) 0 T hT
    intro U hU _ _
    rw [clippedProductMoment_eq D ht G {i,l} U (forward 0 U (Deletion.from_strict hU))]
    ring
  rw [e1, hPred, ← hsub, hcongr]

public theorem Subtract : SKSharp.ErrSubtractStatement := by
  intro r h i l _
  obtain ⟨C, hC, hG⟩ := finite_bound r.G
  exact subtract_core r.D r.ht.1 r.Q r.a r.b r.G hC
    (fun w => by rw [Real.norm_eq_abs]; exact hG w) r.tree h.ho r.p r.I i l

end SKSharp.Errors.Proofs
