module
public import SX.Errors.Statements.Scalar

namespace SKSharp.Errors.Proofs

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open SKSharp.Heat SKSharp.Scalar

private theorem transition_sign (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (n : ℕ) (F : ℝ → ℝ) (hF : Measurable F)
    (hs : ∀ z, F (-z) = (-1:ℝ)^n * F z) (x : ℝ) :
    scalarTransitionExpectation t μ a b hab F (-x) =
      (-1:ℝ)^n * scalarTransitionExpectation t μ a b hab F x := by
  rw [scalarTransition_reflection t hβ μ a b hab hF x,
    show (fun z => F (-z)) = fun z => (-1:ℝ)^n * F z from funext hs]
  unfold scalarTransitionExpectation
  simp only [integral_const_mul]

mutual

  private theorem tree_neg (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure) {X : Type} :
      (T : CompactTree X) → ∀ (a : ClockLevel) (x : ℝ),
        scalarTreeValue t μ a T (-x) = (-1:ℝ)^(CompactTree.labels T).card * scalarTreeValue t μ a T x
    | .leaf A, a, x => by
      by_cases h : A.card % 2 = 0
      · have he : (-1:ℝ)^A.card = 1 := Even.neg_one_pow (Nat.even_iff.mpr h)
        simp only [scalarTreeValue, CompactTree.labels, h, ite_true]
        rw [he, one_mul]
      · have ho : Odd A.card := Nat.odd_iff.mpr (by omega)
        have hm : scalarMagnetization t μ a (-x) = -scalarMagnetization t μ a x :=
          FRSB.parisiGradient_odd t hβ μ (a:ℝ) x a.property
        simp only [scalarTreeValue, CompactTree.labels, h, ite_false]
        rw [ho.neg_one_pow, neg_one_mul]
        exact hm
    | .fork q cs, a, x => by
      have hF : Measurable (scalarForestValue t μ (max a q) cs) :=
        (scalarForestValue_control t μ cs (max a q)).1.measurable
      have hs : ∀ z, scalarForestValue t μ (max a q) cs (-z) =
          (-1:ℝ)^(CompactTree.forestLabels cs).card * scalarForestValue t μ (max a q) cs z :=
        fun z => forest_neg t hβ μ cs (max a q) z
      have key := transition_sign t hβ μ a (max a q) (le_max_left a q)
        (CompactTree.forestLabels cs).card (scalarForestValue t μ (max a q) cs) hF hs x
      simp only [scalarTreeValue, CompactTree.labels]
      unfold compactTransition
      exact key

  private theorem forest_neg (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure) {X : Type} :
      (cs : CompactForest X) → ∀ (a : ClockLevel) (x : ℝ),
        scalarForestValue t μ a cs (-x) =
          (-1:ℝ)^(CompactTree.forestLabels cs).card * scalarForestValue t μ a cs x
    | .nil, a, x => by
      simp [scalarForestValue, CompactTree.forestLabels]
    | .cons T ts, a, x => by
      have hl : (CompactTree.forestLabels (CompactForest.cons T ts)).card =
          (CompactTree.labels T).card + (CompactTree.forestLabels ts).card := by
        simp only [CompactTree.forestLabels, Multiset.card_add]
      simp only [scalarForestValue]
      rw [tree_neg t hβ μ T a x, forest_neg t hβ μ ts a x, hl, pow_add]
      ring
end

public theorem Reflection : SKSharp.ErrReflectionStatement := by
  unfold SKSharp.ErrReflectionStatement
  intro β hβ μ q X T y
  exact tree_neg β hβ μ T q y

end SKSharp.Errors.Proofs
