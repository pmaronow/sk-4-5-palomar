module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Heat.Sites

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology
open SKSharp.Thermal CompactShape CompactTree MarkedNames Cavity Placement

private theorem endpointProductMoment_weak {O : Type} (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O))
    (hT : Deletion.Ordered (0 : ClockLevel) T) :
    endpointProductMoment D ht φ G A T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun z => G (old z) * ∏ i ∈ A, φ (markedFluctuation D i T z)) := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : clockOrdered 0 t c := Sites.forward 0 T hT
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho, mapClocks_id]
  conv_rhs => rw [← he, CompactTree.namedEval_realize]
  rfl

private theorem endpointCubicTest_eq_truncated {O : Type} (D : Trial) (ht : 0 < D.ρ) {n : ℕ}
    (Q : CompactRow n) (τ : ℝ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Finset ℕ) (T : CompactTree (Name O)) (hT : Deletion.Ordered (0 : ClockLevel) T) :
    endpointCubicTest D ht Q (SKUpper.clip τ) G L A T =
      scalarFactor Q D.profile.val L A T * truncatedProductMoment D ht τ G A T := by
  unfold endpointCubicTest
  rw [endpointProductMoment_weak D ht (SKUpper.clip τ) G A T hT]
  rfl

private theorem run_congr_deletion {X : Type} (w : CompactWeights) (xs : List X) :
    ∀ (T : CompactTree X) (f g : CompactTree X → ℝ),
      Deletion.Ordered (0 : ClockLevel) T →
      (∀ U, Deletion.Ordered (0 : ClockLevel) U → f U = g U) →
      T.run w 0 xs f = T.run w 0 xs g := by
  induction xs with
  | nil =>
    intro T f g hT e
    show f T = g T
    exact e T hT
  | cons x xs ih =>
    intro T f g hT e
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x 0 T hT _ _ (fun u hu => ih u f g hu e)

end SKSharp.Heat.Sites

namespace SKSharp.Heat.Placement

open CompactShape CompactTree SKSharp.Scalar

private theorem comb_ordered_weak {X : Type} (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (a : ClockLevel),
      List.Pairwise (· ≤ ·) (a :: (b.map Prod.fst ++ [p])) →
      Deletion.Ordered a (combTree x y p b) := by
  intro b
  induction b with
  | nil =>
    intro a h
    have hap : a ≤ p := by simpa using h
    rw [comb_empty]
    simp [scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest, hap]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    intro a h
    have haq : a ≤ q := (List.pairwise_cons.mp h).1 q (by simp)
    have h1 : List.Pairwise (· ≤ ·) (q :: (b.map Prod.fst ++ [p])) :=
      (List.pairwise_cons.mp h).2
    rw [comb_cons]
    simp only [Deletion.Ordered, Deletion.OrderedForest, twig, true_and, and_true]
    exact ⟨haq, ih q h1⟩

end SKSharp.Heat.Placement

namespace SKSharp.Short.Proofs

private theorem jointTree_weak_ordered {j : ℕ} (x : SKSharp.JointTimes j)
    (hw : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], (0 : SKSharp.Heat.ClockLevel) ≤ p) :
    SKSharp.Heat.Deletion.Ordered (0 : SKSharp.Heat.ClockLevel) (SKSharp.jointTree x) := by
  have hmap : (SKSharp.jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def]
  unfold SKSharp.jointTree
  apply SKSharp.Heat.Placement.comb_ordered_weak
  rw [hmap]
  exact List.pairwise_cons.mpr ⟨fun y hy => hpos y hy, hw⟩

public theorem PrimitiveEndpointRead : SKSharp.Primitive.EndpointReadStatement := by
  unfold SKSharp.Primitive.EndpointReadStatement SKSharp.Primitive.EndpointRead
  intro β r o x hx G _hG
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Set.Ioo (0 : SKSharp.Heat.ClockLevel) 1 := hx
  have hT := jointTree_weak_ordered x hx'.1
    (fun p hp => (Set.mem_Ioo.mp (hx'.2 p hp)).1.le)
  simp only [SKSharp.Primitive.value, SKSharp.shortClippedFresh, SKSharp.Primitive.coeff]
  congr 1
  refine SKSharp.Heat.Sites.run_congr_deletion _ _ _ _ _ hT ?_
  intro U hU
  unfold SKSharp.Primitive.literal
  split_ifs with hc
  · exact (SKSharp.Heat.Sites.endpointCubicTest_eq_truncated r.D r.ht.1 r.Q o.b G
      (SKSharp.Primitive.feature o) (SKSharp.Primitive.marksA o) U hU).symm
  · rfl

end SKSharp.Short.Proofs
