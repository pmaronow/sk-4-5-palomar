module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Cavity

private theorem zeroCurrent_const {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (G : (O → Configuration D.N) → ℝ) (T : CompactTree (Name O))
    (p : Level) (pool : Labels) (hp : 2 ≤ pool.card) (c : ℝ)
    (h : ∀ i j, i ≠ j → offResponse D ht Q a b G i j p T = c) :
    combZeroCurrent D ht Q a b G T p pool = Q.alpha ^ 2 / 8 * c := by
  unfold combZeroCurrent
  congr 1
  rw [← poolAverage_const pool hp c]
  unfold poolAverage
  congr 1
  refine Finset.sum_congr rfl fun A hA => ?_
  have hc : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  exact h (combMark A) (combMark (A.erase (combMark A))) (combMark_pair hc).1

private theorem jointTree_ordered (p : Level) :
    (jointTree ((fun _ : Fin 0 => p), p)).orderedForks := by
  simp [jointTree, jointPast, SKSharp.Heat.Placement.comb_empty,
    SKSharp.Scalar.scalarPairTree, CompactTree.twig, CompactTree.orderedForks,
    CompactTree.orderedForest]

private theorem pm_zero {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (U : CompactTree (Name O)) (i : ℕ)
    (hi : i ∈ A) (h : U.shareLeaf (mark i false) (mark i true)) :
    productMoment D ht G A U = 0 := by
  have hm : ∀ w : Name O → Configuration D.N, ∏ l ∈ A, markedFluctuation D l U w = 0 :=
    fun w => Finset.prod_eq_zero hi (by simp [markedFluctuation, h])
  simp only [productMoment, CompactTree.namedEval, hm, mul_zero, integral_zero]

private theorem fresh_two {n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n) (p : Level) :
    shortFreshTerm D ht Q ((fun _ : Fin 0 => p), p) (fun _ => 1) 2 =
      (Q.alpha / 2) ^ 2 / 2 *
        offResponse D ht Q ((none, false) : JointName 0) ((none, true) : JointName 0)
          (fun _ => 1) 0 1 p (jointTree ((fun _ : Fin 0 => p), p)) := by
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hr : Finset.range 2 = ({0, 1} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro hx <;> omega
  unfold shortFreshTerm offResponse gatedProductRun
  dsimp only
  rw [hfac, hr]
  congr 1
  apply run_congr (keep := fun _ => False) _ (fun _ _ => id) 0 _ (jointTree_ordered p)
  intro U _ _ _
  by_cases h0 : U.shareLeaf (mark 0 false) (mark 0 true)
  · have hz : productMoment D ht (fun _ => 1) {0, 1} U = 0 :=
      pm_zero D ht (fun _ => 1) {0, 1} U 0 (by simp) h0
    simp [hz]
  by_cases h1 : U.shareLeaf (mark 1 false) (mark 1 true)
  · have hz : productMoment D ht (fun _ => 1) {0, 1} U = 0 :=
      pm_zero D ht (fun _ => 1) {0, 1} U 1 (by simp) h1
    simp [hz]
  have hf0 := off_gate_single (p := p) (m := 0) h0
  have hf1 := off_gate_single (p := p) (m := 1) h1
  simp only [clockGateProduct, offGates, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, hf0, hf1]
  by_cases e0 : U.sharedLevel (mark 0 false) (mark 0 true) = p <;>
    by_cases e1 : U.sharedLevel (mark 1 false) (mark 1 true) = p <;> simp [e0, e1]

public theorem MeanFresh : SKSharp.Mean.FreshStatement := by
  intro s n x f p h
  have hpool : 2 ≤ shortTiePool.card := by simp [shortTiePool]
  have hZ := zeroCurrent_const x.D f.ht.1 f.Q ((none, false) : JointName 0)
    ((none, true) : JointName 0) (fun _ => 1) (jointTree ((fun _ : Fin 0 => p), p)) p
    shortTiePool hpool
    (offResponse x.D f.ht.1 f.Q ((none, false) : JointName 0) ((none, true) : JointName 0)
      (fun _ => 1) 0 1 p (jointTree ((fun _ : Fin 0 => p), p)))
    (fun i j hij => h i j hij)
  have hE : f.meanEntry p 3 = combZeroCurrent x.D f.ht.1 f.Q ((none, false) : JointName 0)
      ((none, true) : JointName 0) (fun _ => 1) (jointTree ((fun _ : Fin 0 => p), p)) p
      shortTiePool := rfl
  have hF := fresh_two x.D f.ht.1 f.Q p
  unfold SKSharp.ShortFrame.meanFree
  rw [hE, hZ, hF]
  ring

end SKSharp.Short.Proofs
