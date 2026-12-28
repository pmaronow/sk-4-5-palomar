module
public import LowerDiscreteSquare
public import Power

@[expose] public section

open MeasureTheory Set Finset
open scoped InnerProductSpace

namespace SKSharp.DiscreteSquare
noncomputable section

private theorem endpoint_sum (j n : ℕ) {J : ℕ → ℝ}
    (hm : Monotone J) (h₀ : J 0 = 0) :
    J n^(j+2) ≤ ((j:ℝ)+2)*(∑ i ∈ range n,
      (J (i+1)^(j+1)-J i^(j+1))*(J n-J i)) := by
  let V (x : ℝ) := ((j:ℝ)+2)*J n*x^(j+1)-((j:ℝ)+1)*x^(j+2)
  have hn (i : ℕ) : 0 ≤ J i := h₀ ▸ hm (Nat.zero_le i)
  have hstep (i : ℕ) :
      V (J (i+1))-V (J i) ≤ ((j:ℝ)+2)*(J (i+1)^(j+1)-J i^(j+1))*(J n-J i) := by
    have h := Prefix.young (j+1) (hn (i+1)) (hn i)
    push_cast at h
    unfold V
    rw [pow_succ (J i) (j+1)]
    rw [pow_succ (J i) (j+1)] at h
    nlinarith only [h]
  have hval : V (J n)-V (J 0) = J n^(j+2) := by
    unfold V
    rw [h₀, zero_pow (by omega : j+1 ≠ 0), zero_pow (by omega : j+2 ≠ 0),
      pow_succ (J n) (j+1)]
    ring
  rw [← hval, ← sum_range_sub (fun i => V (J i)) n, mul_sum]
  exact sum_le_sum fun i _ => (hstep i).trans_eq (by ring)

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {X : ℕ → Ω → E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem displacement_le {a b : E} {H : ℝ} (ha : ‖a‖^2 ≤ H) (hb : ‖b‖^2 ≤ H) :
    ‖a-b‖^2 ≤ 4*H :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [ha,hb,sq_nonneg (‖a‖-‖b‖)])

theorem moment_le (hX : Martingale X F P) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ B) (j n : ℕ) {H : Ω → ℝ}
    (hH : MemLp H ⊤ P) (hdom : ∀ i ≤ n, ∀ ω, ‖X i ω‖^2 ≤ H ω) :
    (∫ ω, energy X n ω^(j+2) ∂P) ≤ (8*((j:ℝ)+2))^(j+2)*(∫ ω, H ω^(j+2) ∂P) := by
  let J := energy X
  let c : ℝ := 8*((j:ℝ)+2)
  let W (i : ℕ) (ω : Ω) := J (i+1) ω^(j+1)-J i ω^(j+1)
  have hE i ω : 0 ≤ J i ω := energy_nonneg X i ω
  have hWpos i ω : 0 ≤ W i ω :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hE i ω) (energy_mono X ω (Nat.le_succ i)) _)
  have hHpos (ω : Ω) : 0 ≤ H ω := (sq_nonneg _).trans (hdom n le_rfl ω)
  have hEbound (i : ℕ) (ω : Ω) : J i ω ≤ i*(2*B)^2 := by
    unfold J energy
    calc
      _ ≤ ∑ l ∈ range i, (2*B)^2 := sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith only [hBound (l+1) ω,hBound l ω])) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hEmeas (i : ℕ) : Measurable (J i) :=
    (energy_measurable hX.stronglyAdapted i).mono (F.le i) le_rfl
  have hElp (i : ℕ) : MemLp (J i) ⊤ P := MemLp.of_bound (hEmeas i).aestronglyMeasurable _
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hE i ω)] using hEbound i ω)
  have hWmeas (i : ℕ) : Measurable[F (i+1)] (W i) :=
    (energy_measurable hX.stronglyAdapted (i+1) |>.pow_const _).sub
      (((energy_measurable hX.stronglyAdapted i).mono (F.mono (Nat.le_succ i)) le_rfl).pow_const _)
  have hWbound (i : ℕ) (ω : Ω) : |W i ω| ≤ (((i+1):ℝ)*(2*B)^2)^(j+1) := by
    rw [abs_of_nonneg (hWpos i ω)]
    exact (sub_le_self _ (pow_nonneg (hE i ω) _)).trans
      (pow_le_pow_left₀ (hE (i+1) ω) (by simpa only [Nat.cast_add,Nat.cast_one] using hEbound (i+1) ω) _)
  have hWlp (i : ℕ) : MemLp (W i) ⊤ P :=
    (Power.boundedPow (hElp (i+1)) _).sub (Power.boundedPow (hElp i) _)
  have hWElp (i l : ℕ) : Integrable (fun ω => W i ω*(J n ω-J l ω)) P :=
    ((hWlp i).fun_mul (r := ⊤) ((hElp n).sub (hElp l))).integrable le_top
  have hWHlp (i : ℕ) : Integrable (fun ω => W i ω*H ω) P :=
    ((hWlp i).fun_mul (r := ⊤) hH).integrable le_top
  have hD (i a b : ℕ) : Integrable (fun ω => W i ω*‖X a ω-X b ω‖^2) P := by
    have hsm (i : ℕ) : StronglyMeasurable (X i) := (hX.stronglyAdapted i).mono (F.le i)
    have hlp : MemLp (fun ω => ‖X a ω-X b ω‖^2) ⊤ P :=
      MemLp.of_bound (((hsm a).sub (hsm b)).norm.measurable.pow_const _).aestronglyMeasurable ((2*B)^2)
        (.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            (by linarith only [hBound a ω,hBound b ω])) 2)
    exact ((hWlp i).fun_mul (r := ⊤) hlp).integrable le_top
  have hsmall (i a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
      (∫ ω, W i ω*‖X a ω-X b ω‖^2 ∂P) ≤ 4*(∫ ω, W i ω*H ω ∂P) := by
    rw [← integral_const_mul]
    apply integral_mono (hD i a b) ((hWHlp i).const_mul 4)
    intro ω
    have h := mul_le_mul_of_nonneg_left
      (displacement_le (hdom a ha ω) (hdom b hb ω)) (hWpos i ω)
    linarith only [h]
  have hstep (i : ℕ) (hi : i ∈ range n) :
      (∫ ω, W i ω*(J n ω-J i ω) ∂P) ≤ 8*(∫ ω, W i ω*H ω ∂P) := by
    have hin : i+1 ≤ n := mem_range.mp hi
    have htest := tested_remaining hX hBound hB (by positivity) hin
      (hWmeas i) (hWbound i)
    have he (ω : Ω) : W i ω*(J n ω-J i ω) =
        W i ω*(J n ω-J (i+1) ω)+W i ω*‖X (i+1) ω-X i ω‖^2 := by
      rw [show J (i+1) ω = J i ω+‖X (i+1) ω-X i ω‖^2 from energy_succ X i ω]
      ring
    calc
      _ = (∫ ω, W i ω*(J n ω-J (i+1) ω) ∂P) +
          ∫ ω, W i ω*‖X (i+1) ω-X i ω‖^2 ∂P := by
        simp_rw [he]
        exact integral_add (hWElp i (i+1)) (hD i (i+1) i)
      _ ≤ _ := by
        change (∫ ω, W i ω*(J n ω-J (i+1) ω) ∂P) = _ at htest
        rw [htest]
        linarith only [hsmall i n (i+1) le_rfl hin, hsmall i (i+1) i hin ((Nat.le_succ i).trans hin)]
  have hpay : (∫ ω, J n ω^(j+2) ∂P) ≤ c*(∫ ω, J n ω^(j+1)*H ω ∂P) := by
    have hI := integral_mono ((Power.boundedPow (hElp n) (j+2)).integrable le_top)
      ((integrable_finsetSum _ (fun i _ => hWElp i i)).const_mul ((j:ℝ)+2))
      (fun ω => endpoint_sum j n (energy_mono X ω) (energy_zero X ω))
    have heq (ω : Ω) : (∑ i ∈ range n,W i ω*H ω) = J n ω^(j+1)*H ω := by
      rw [← sum_mul]
      unfold W
      rw [sum_range_sub (fun i => J i ω^(j+1)) n,
        show J 0 ω=0 from energy_zero X ω,zero_pow (by omega : j+1 ≠ 0),sub_zero]
    calc
      _ ≤ ((j:ℝ)+2)*(∑ i ∈ range n, ∫ ω, W i ω*(J n ω-J i ω) ∂P) := by
        simpa only [integral_const_mul,integral_finsetSum _ (fun i _ => hWElp i i)] using hI
      _ ≤ ((j:ℝ)+2)*(∑ i ∈ range n, 8*(∫ ω, W i ω*H ω ∂P)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hstep) (by positivity)
      _ = _ := by
        rw [← mul_sum,← integral_finsetSum _ (fun i _ => hWHlp i)]
        simp_rw [heq]
        unfold c
        ring
  have hc : 0 ≤ c := by unfold c; positivity
  have hjp : Integrable (fun ω => J n ω^(j+1)*H ω) P :=
    ((Power.boundedPow (hElp n) (j+1)).fun_mul (r := ⊤) hH).integrable le_top
  have hJp : Integrable (fun ω => J n ω^(j+2)) P :=
    (Power.boundedPow (hElp n) (j+2)).integrable le_top
  have hHp : Integrable (fun ω => H ω^(j+2)) P :=
    (Power.boundedPow hH (j+2)).integrable le_top
  have hy := integral_mono (hjp.const_mul (((j:ℝ)+2)*c))
    ((hJp.const_mul ((j:ℝ)+1)).add (hHp.const_mul (c^(j+2)))) (fun ω => by
      have h := Prefix.young (j+1) (hE n ω) (mul_nonneg hc (hHpos ω))
      push_cast at h
      rw [mul_pow] at h
      simpa only [Pi.add_apply,mul_assoc,mul_left_comm c,add_assoc,one_add_one_eq_two] using h)
  rw [integral_const_mul] at hy
  have heq := integral_add (hJp.const_mul ((j:ℝ)+1)) (hHp.const_mul (c^(j+2)))
  rw [integral_const_mul,integral_const_mul] at heq
  have hy' := hy.trans_eq heq
  have hmul := mul_le_mul_of_nonneg_left hpay (show 0 ≤ (j:ℝ)+2 by positivity)
  change _ ≤ c^(j+2)*(∫ ω, H ω^(j+2) ∂P)
  linarith only [hy',hmul]

end
end SKSharp.DiscreteSquare
