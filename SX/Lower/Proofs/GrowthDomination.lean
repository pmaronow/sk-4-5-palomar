module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

private theorem prod_mask_le {k m : ℕ} (hkm : k ≤ m) (f : Fin k → ℝ) (P : Fin k → Prop)
    [DecidablePred P] :
    |∏ i, (if P i then f i else 1)| ≤ 1 + ∑ i, |f i| ^ m := by
  have hS : 0 ≤ ∑ i, |f i| ^ m := Finset.sum_nonneg fun i _ => by positivity
  rw [Finset.abs_prod]
  by_cases hsmall : ∀ i, |f i| ≤ 1
  · have h1 : ∏ i, |(if P i then f i else 1)| ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        split_ifs with h
        · exact hsmall i
        · simp
    linarith
  · simp only [not_forall, not_le] at hsmall
    obtain ⟨i0, hi0⟩ := hsmall
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) hne
    have hM1 : 1 ≤ |f j| := le_trans hi0.le (hj i0 (Finset.mem_univ _))
    have h1 : ∏ i, |(if P i then f i else 1)| ≤ ∏ _i : Fin k, |f j| := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        split_ifs with h
        · exact hj i (Finset.mem_univ _)
        · simpa using hM1
    have h2 : (∏ _i : Fin k, |f j|) = |f j| ^ k := by simp
    have h3 : |f j| ^ k ≤ |f j| ^ m := pow_le_pow_right₀ hM1 hkm
    have h4 : |f j| ^ m ≤ ∑ i, |f i| ^ m :=
      Finset.single_le_sum (f := fun i => |f i| ^ m) (fun i _ => by positivity)
        (Finset.mem_univ j)
    linarith

public theorem GrowthDomination : SKSharp.Low.GrowthDominationStatement := by
  intro norm P g A p X hX hpoly s hs B hB
  have hd : SKSharp.Low.depth s ≤ X.d := by
    unfold SKSharp.Low.depth
    omega
  have hm : 0 < X.n - 1 := by
    have := X.hn
    omega
  have hNm : X.D.N = X.n - 1 + 1 := by
    rw [X.hN]
    have := X.hn
    omega
  have hlen : s.length ≤ SKSharp.Low.growthOrder s := by
    unfold SKSharp.Low.growthOrder SKSharp.Low.depth
    omega
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region :=
    ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  filter_upwards [hae] with x hx

  have hcen : ∀ i : Fin s.length,
      X.Q.center (X.past s x i) = expectedSelfOverlap X.D (X.past s x i) := by
    intro i
    have hstrict := (hX.strict s hd false x hx).2
    have hl : X.past s x i ∈ List.ofFn (X.past s x) ++ [X.mark s false x] := by
      simp
    have hmem : X.past s x i ∈ freeSupport X.D := (hstrict _ hl).2
    obtain ⟨-, -, -, -, -, -, -, -, hp⟩ :=
      norm X.D (X.n - 1) hm hNm X.ht X.hc X.mass
    exact (hp _ hmem).2.1
  obtain ⟨-, c, hc1, hc2⟩ := hpoly s hs x hx
  intro z
  rw [hc2 (X.n - 1) z]

  have hL : ∀ i : Fin s.length,
      Heat.Spine.localOldRestPower X.Q (X.past s x i) (B i).w ((B i).j + 1)
        (some i, false) (some i, true) z
        = |X.growthFactor (X.n - 1) s i x z| ^ SKSharp.Low.growthOrder s := by
    intro i
    rw [hB.order i, hB.width i]
    unfold Heat.Spine.localOldRestPower SKSharp.Low.Sample.growthFactor
    rw [hcen i]
  have hnn : ∀ i : Fin s.length,
      0 ≤ Heat.Spine.localOldRestPower X.Q (X.past s x i) (B i).w ((B i).j + 1)
        (some i, false) (some i, true) z := by
    intro i
    unfold Heat.Spine.localOldRestPower
    positivity
  have hB0 : 0 ≤ 1 + ∑ i : Fin s.length,
      Heat.Spine.localOldRestPower X.Q (X.past s x i) (B i).w ((B i).j + 1)
        (some i, false) (some i, true) z :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hnn i)
  have hprod : ∀ a : Fin (s.length + 1),
      |∏ i : Fin s.length, (if a.val ≤ i.val then X.growthFactor (X.n - 1) s i x z else 1)|
        ≤ 1 + ∑ i : Fin s.length,
          Heat.Spine.localOldRestPower X.Q (X.past s x i) (B i).w ((B i).j + 1)
            (some i, false) (some i, true) z := by
    intro a
    have h := prod_mask_le hlen (fun i => X.growthFactor (X.n - 1) s i x z)
      (fun i => a.val ≤ i.val)
    simp only [hL]
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc1 hB0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hprod a) (abs_nonneg _)

end SKSharp.Lower.Proofs
