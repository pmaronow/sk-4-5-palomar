module
public import SX.Short.Statements.PrimitivePanels
public import HeatCubicSiteEnergy
public import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal
open SKSharp.Thermal SKSharp.Path SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree
open SKSharp.Heat.MarkedNames Cavity SKSharp.Heat.Sites

private theorem clipProd_le {a : ℕ} (ha : 2 ≤ a) {b : ℝ} (hb : 0 ≤ b) (x : ℕ → ℝ) :
    |∏ i ∈ Finset.range a, SKUpper.clip b (x i)| ≤ b ^ (a - 2) * (|x 0| * |x 1|) := by
  have h0 : (0 : ℕ) ∈ Finset.range a := Finset.mem_range.mpr (by omega)
  have h1 : (1 : ℕ) ∈ (Finset.range a).erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩
  have hsplit : ∏ i ∈ Finset.range a, SKUpper.clip b (x i) =
      SKUpper.clip b (x 0) * (SKUpper.clip b (x 1) *
        ∏ i ∈ ((Finset.range a).erase 0).erase 1, SKUpper.clip b (x i)) := by
    rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h1]
  have hrest : |∏ i ∈ ((Finset.range a).erase 0).erase 1, SKUpper.clip b (x i)| ≤ b ^ (a - 2) := by
    have hc : (((Finset.range a).erase 0).erase 1).card = a - 2 := by
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0, Finset.card_range]
      omega
    rw [Finset.abs_prod]
    have hle : ∏ i ∈ ((Finset.range a).erase 0).erase 1, |SKUpper.clip b (x i)| ≤
        ∏ i ∈ ((Finset.range a).erase 0).erase 1, b :=
      Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => clip_abs_bound hb)
    rw [Finset.prod_const, hc] at hle
    exact hle
  rw [hsplit, abs_mul, abs_mul]
  have e0 : |SKUpper.clip b (x 0)| ≤ |x 0| := clip_abs_le_input hb
  have e1 : |SKUpper.clip b (x 1)| ≤ |x 1| := clip_abs_le_input hb
  calc |SKUpper.clip b (x 0)| *
        (|SKUpper.clip b (x 1)| *
          |∏ i ∈ ((Finset.range a).erase 0).erase 1, SKUpper.clip b (x i)|)
      ≤ |x 0| * (|x 1| * b ^ (a - 2)) :=
        mul_le_mul e0 (mul_le_mul e1 hrest (abs_nonneg _) (abs_nonneg _)) (by positivity)
          (abs_nonneg _)
    _ = b ^ (a - 2) * (|x 0| * |x 1|) := by ring

private theorem twoSq_le_sum {a : ℕ} (ha : 2 ≤ a) (x : ℕ → ℝ) :
    |x 0| ^ 2 + |x 1| ^ 2 ≤ ∑ i ∈ Finset.range a, |x i| ^ 2 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range a := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  calc |x 0| ^ 2 + |x 1| ^ 2 = ∑ i ∈ ({0, 1} : Finset ℕ), |x i| ^ 2 := by
        rw [Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)]
    _ ≤ ∑ i ∈ Finset.range a, |x i| ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)

private theorem twoSq_pointwise {a : ℕ} (ha : 2 ≤ a) {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (g : ℝ) (hg : |g| ≤ C) (x : ℕ → ℝ) :
    |g * ∏ i ∈ Finset.range a, SKUpper.clip b (x i)| ≤
      C * b ^ (a - 2) * ∑ i ∈ Finset.range a, |x i| ^ 2 := by
  rw [abs_mul]
  have hP := clipProd_le ha hb x
  have hS := twoSq_le_sum ha x
  have hpq : |x 0| * |x 1| ≤ |x 0| ^ 2 + |x 1| ^ 2 := by
    nlinarith [sq_nonneg (|x 0| - |x 1|), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  have hpow : 0 ≤ b ^ (a - 2) := pow_nonneg hb _
  have hbound : b ^ (a - 2) * (|x 0| * |x 1|) ≤ b ^ (a - 2) * ∑ i ∈ Finset.range a, |x i| ^ 2 :=
    mul_le_mul_of_nonneg_left (hpq.trans hS) hpow
  calc |g| * |∏ i ∈ Finset.range a, SKUpper.clip b (x i)|
      ≤ C * (b ^ (a - 2) * ∑ i ∈ Finset.range a, |x i| ^ 2) :=
        mul_le_mul hg (hP.trans hbound) (abs_nonneg _) hC
    _ = C * b ^ (a - 2) * ∑ i ∈ Finset.range a, |x i| ^ 2 := by ring

public theorem PrimitiveTwoSquares : SKSharp.Primitive.TwoSquaresStatement := by
  intro β r o U hU hL G hG
  have ha : 2 ≤ o.a := (Finset.mem_Icc.mp o.bound).1
  unfold SKSharp.Heat.Sites.truncatedProductMoment SKSharp.Heat.CompactTree.namedEval
  dsimp only
  let _ := outcomeSingleton (S := Configuration r.D.N) (shapeOf U).1
  let _ : IsProbabilityMeasure (spinLaw (trialCompleted r.D r.ht.1) r.D.profile.val r.D.s
      (shapeOf U).1 (shapeOf U).2) := spinLaw_probability _ _ _ _ _
  have hPt : ∀ z : Outcome (Configuration r.D.N) (shapeOf U).1,
      |G (old ((shapeOf U).1.readName z)) *
          ∏ i ∈ SKSharp.Primitive.marksA o,
            SKUpper.clip o.b (markedFluctuation r.D i U ((shapeOf U).1.readName z))| ≤
        SKSharp.Primitive.amount o *
          ∑ i ∈ SKSharp.Primitive.marksA o, |markedFluctuation r.D i U ((shapeOf U).1.readName z)| ^ 2 :=
    fun z => twoSq_pointwise ha o.pos.le o.nonneg _ (hG _) _
  refine abs_integral_le_integral_abs.trans
    (le_trans (integral_mono Integrable.of_finite Integrable.of_finite hPt) (le_of_eq ?_))
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact fluctuationPower_read r.D r.hn r.hN r.ht r.hc
    (SKSharp.actualFree_atomless r.clock r.mass) U hU hL hi (by norm_num)

end SKSharp.Short.Proofs
