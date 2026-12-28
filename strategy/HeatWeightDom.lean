module
public import HeatJointFourth
public import SitesRestore

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {ι : Type} [Fintype ι]
namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

theorem normalizedPower_dom (H : (O → Configuration n) → ℝ)
    (F : ι → (O → Configuration n) → ℝ) (c : ι → ℝ)
    (hH : ∀ w, 0≤H w) (h : ∀ w, H w ≤ ∑ i, c i * F i w)
    (A : Labels) (e : ℕ → ℕ) (B : P.MarkTree O) :
    P.normalizedPower H A e B ≤ ∑ i, c i * P.normalizedPower (F i) A e B := by
  let G := fun i a => c i * P.powerTest (F i) A e B a
  have hg (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
      |P.powerTest H A e B a| ≤ ∑ i, G i a := by
    rw [abs_of_nonneg (P.powerTest_nonneg H hH A e B a)]
    unfold G powerTest
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h _) (Finset.prod_nonneg fun _ _ => by positivity)
  have h₁ := P.one_jointValue_abs_le hg 1 B
  rw [P.jointValue_finsetSum,abs_of_nonneg (P.one_jointValue_nonneg (P.powerTest_nonneg H hH A e B) 1 B)] at h₁
  unfold normalizedPower
  refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (Cascade.rootNormalizer_pos _ _).le)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold G; rw [P.jointValue_const_mul,mul_left_comm]

theorem variation_dom (H : (O → Configuration n) → ℝ)
    (F : ι → (O → Configuration n) → ℝ) (c : ι → ℝ)
    (hH : ∀ w, 0≤H w) (h : ∀ w, H w ≤ ∑ i, c i * F i w)
    (A : Labels) (e : ℕ → ℕ) (B : P.MarkTree O) (hLive : Live P.rootIndex B) :
    let l := tags (marks (O := O)) A
    let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l B
    S (P.normalizedPower H A e) ≤ ∑ i, c i * S (P.normalizedPower (F i) A e) := by
  let l := tags (marks (O := O)) A
  let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l B
  have hFin : FiniteSum S := finite_variationSum ..
  have hPos : Positive S := P.signedGrid.nonneg l hLive
  have hSupp : Supported S (fun _ => True) := fun f g h => congrArg S (funext fun t => h t trivial)
  have h' := hPos.mono hFin hSupp (fun t _ => P.normalizedPower_dom H F c hH h A e t)
  rw [hFin.sum] at h'
  exact h'.trans_eq (Finset.sum_congr rfl fun i _ => hFin.mul (c i) _)

end SKRow.Schedule

end
end SKSharp.Heat
