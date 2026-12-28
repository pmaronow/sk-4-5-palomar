module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open SKSharp.Heat SKSharp.Scalar

private theorem transition_sign (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a ≤ b) (n : ℕ) (F : ℝ → ℝ) (hF : Measurable F)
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

private theorem selected_zero (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    {X : Type} (K : X → Bool) (B : CompactTree X)
    (hodd : Odd (CompactTree.labels (selectTreeMarks K B)).card) :
    scalarTreeValue t μ a (selectTreeMarks K B) 0 = 0 := by
  have h := tree_neg t hβ μ (selectTreeMarks K B) a 0
  rw [neg_zero, hodd.neg_one_pow] at h
  linarith

private theorem bound_of_deriv (f J : ℝ → ℝ) (C : ℝ) (hd : ∀ x, HasDerivAt f (J x) x)
    (hb : ∀ x, ‖J x‖ ≤ C) (hf0 : f 0 = 0) (y : ℝ) : |f y| ≤ C * |y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt)
    (fun x _ => by rw [(hd x).deriv]; exact hb x) (mem_univ 0) (mem_univ y)
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

private theorem slopeCap_le (t β : ℝ) (ht : 0 ≤ t) (htβ : t ≤ β) (n : ℕ) :
    scalarTreeSlopeCap t n ≤ scalarTreeSlopeCap β n := by
  unfold scalarTreeSlopeCap
  have hsq : t^2 ≤ β^2 := by nlinarith
  have hexp : Real.exp (t^2) ≤ Real.exp (β^2) := Real.exp_le_exp.mpr hsq
  have hp : (Real.exp (t^2))^n ≤ (Real.exp (β^2))^n := by gcongr
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)

public theorem CubicOdd : SKSharp.EL.CubicOddStatement := by
  unfold SKSharp.EL.CubicOddStatement SKSharp.EL.CubicBranch
  intro β _hβ t ht μ a K B hB hodd y
  have htpos : 0 < t := ht.1
  have htβ : t ≤ β := ht.2
  have ht0 : t ≠ 0 := htpos.ne'
  have hodd' : Odd (CompactTree.labels (selectTreeMarks K B)).card := hodd
  have hz : scalarTreeValue t μ a (selectTreeMarks K B) 0 = 0 :=
    selected_zero t ht0 μ a K B hodd'
  have hb : ∀ x, ‖(scalarTreePayoffJet t ht0 μ a (selectTreeMarks K B)).first x‖ ≤
      scalarTreeSlopeCap β 18 := by
    intro x
    refine (scalarTree_spatialSlope_bound t ht0 μ a (selectTreeMarks K B) x).trans ?_
    rw [selectTreeMarks_size]
    exact (scalarTreeSlopeCap_mono t hB).trans (slopeCap_le t β htpos.le htβ 18)
  have hd : ∀ x, HasDerivAt (scalarTreeValue t μ a (selectTreeMarks K B))
      ((scalarTreePayoffJet t ht0 μ a (selectTreeMarks K B)).first x) x :=
    fun x => (scalarTreePayoffJet t ht0 μ a (selectTreeMarks K B)).hasFirst x
  exact bound_of_deriv (scalarTreeValue t μ a (selectTreeMarks K B))
    (scalarTreePayoffJet t ht0 μ a (selectTreeMarks K B)).first (scalarTreeSlopeCap β 18)
    hd hb hz y

end SKSharp.EarlyLong.Proofs
