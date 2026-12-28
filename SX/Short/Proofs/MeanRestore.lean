module
public import SX.Short.Statements.MeanRest

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

private theorem restore_expansion_nonneg (d : ℝ) (r ℓ : ℕ) :
    0 ≤ SKSharp.Heat.Sites.expansionFactor d r ℓ := by
  unfold SKSharp.Heat.Sites.expansionFactor
  refine mul_nonneg ?_ ?_
  · unfold SKSharp.Heat.jointRemainderFactor
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le
  · unfold SKSharp.Heat.Sites.retention
    positivity

private theorem restore_fifthCap_nonneg {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ SKSharp.Mean.fifthCap x := by
  have hr : (0:ℝ) ≤ x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hρ : (0:ℝ) ≤ x.D.ρ := x.O.timeRange.1
  have hM : (0:ℝ) ≤ x.M :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)
  unfold SKSharp.Mean.fifthCap
  refine mul_nonneg ?_ (add_nonneg (div_nonneg (Real.rpow_nonneg hr _) hM) (pow_nonneg hr _))
  unfold SKSharp.Heat.Sites.frameFactor
  positivity

private theorem restore_pool_sum_le (g : ℕ → ℝ) (c : ℝ) (h : ∀ i, g i ≤ c) :
    ∑ i ∈ SKSharp.shortTiePool, g i ≤ 5 * c := by
  calc ∑ i ∈ SKSharp.shortTiePool, g i ≤ ∑ i ∈ SKSharp.shortTiePool, c :=
        Finset.sum_le_sum (fun i _ => h i)
    _ = 5 * c := by
        simp [SKSharp.shortTiePool, Finset.sum_const, Finset.card_range]

public theorem MeanRestore : SKSharp.Mean.RestoreStatement := by
  intro hSite hPhys hGrowth s
  obtain ⟨C, hC⟩ := hGrowth s.β s.beta 4 (by norm_num)
  refine ⟨C * (0+1)^2, ?_⟩
  intro n x f p hp hS hfifth
  have hβ : x.D.β = s.β := x.time.2.1
  have H := hC x.D f.m f.hm f.size hβ f.ht f.hc 0 (SKSharp.Mean.chart p)
  obtain ⟨-, -, hexp, hsiteB⟩ := H
  have hB : (0:ℝ) ≤ (2:ℝ)^(C*(0+1)^2) := by positivity

  have hsiteE := hSite hPhys f p hp hS
  have hE0 : 0 ≤ siteError f.Q x.D.profile.val (fun _ : JointName 0 → Configuration f.m => 1)
      (fun _ : JointName 0 → Configuration (f.m+1) => 1) (jointTree (SKSharp.Mean.chart p)) :=
    SKSharp.Heat.Sites.siteError_nonneg f.Q x.D.profile.val _ _ _
  have hS1 : SKSharp.Mean.site f p ≤ (2:ℝ)^(C*(0+1)^2) * (s.β^2/(x.D.N:ℝ)) :=
    (hsiteB _ hE0).trans (mul_le_mul_of_nonneg_left hsiteE hB)

  have hS5 : ∑ i ∈ SKSharp.shortTiePool,
      singlePrice x.D f.Q (fun _ => 1) (jointTree (SKSharp.Mean.chart p)) i 5
        ≤ 5 * SKSharp.Mean.fifthCap x :=
    restore_pool_sum_le (fun i => singlePrice x.D f.Q (fun _ => 1)
      (jointTree (SKSharp.Mean.chart p)) i 5) _ hfifth
  have hE4 := restore_expansion_nonneg (scalarSpeed x.D) 4
    (jointTree (SKSharp.Mean.chart p)).leafCount
  have hC5 : 0 ≤ 5 * SKSharp.Mean.fifthCap x :=
    mul_nonneg (by norm_num) (restore_fifthCap_nonneg x)
  have hF : SKSharp.Mean.fifth f p ≤ (2:ℝ)^(C*(0+1)^2) * (5 * SKSharp.Mean.fifthCap x) := by
    show SKSharp.Heat.Sites.expansionFactor (scalarSpeed x.D) 4
        (jointTree (SKSharp.Mean.chart p)).leafCount *
        (∑ i ∈ SKSharp.shortTiePool,
          singlePrice x.D f.Q (fun _ => 1) (jointTree (SKSharp.Mean.chart p)) i 5) ≤ _
    exact (mul_le_mul_of_nonneg_left hS5 hE4).trans (mul_le_mul_of_nonneg_right hexp hC5)

  have hR : |f.meanRest p| ≤ SKSharp.Mean.fifth f p + SKSharp.Mean.site f p :=
    hS.2.2.2.2.2.2.2
  show |f.meanRest p| ≤ (2:ℝ)^(C*(0+1)^2) * (5 * SKSharp.Mean.fifthCap x + s.β^2/(x.D.N:ℝ))
  rw [mul_add]
  exact hR.trans (add_le_add hF hS1)

end SKSharp.Short.Proofs
