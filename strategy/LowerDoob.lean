module
public import LowerSquareMoment
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

open MeasureTheory Finset
namespace SKSharp.LowerDoob
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ ‹MeasurableSpace Ω›} {Z : ℕ → Ω → ℝ}

def runMax (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun ω => max (runMax Z i ω) (Z i ω)

omit [MeasurableSpace Ω] in
theorem runMax_mono (Z : ℕ → Ω → ℝ) (ω : Ω) : Monotone (fun i => runMax Z i ω) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

omit [MeasurableSpace Ω] in
theorem runMax_nonneg (Z : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    0 ≤ runMax Z i ω :=
  runMax_mono Z ω (Nat.zero_le i)

omit [MeasurableSpace Ω] in
theorem le_runMax (Z : ℕ → Ω → ℝ) {i n : ℕ} (hi : i ≤ n) (ω : Ω) :
    Z i ω ≤ runMax Z (n+1) ω :=
  (le_max_right (runMax Z i ω) (Z i ω)).trans (runMax_mono Z ω (Nat.succ_le_succ hi))

private theorem runMax_measurable (hZ : StronglyAdapted F Z) (i : ℕ) :
    Measurable[F i] (runMax Z (i+1)) := by
  induction i with
  | zero => exact measurable_const.max (hZ 0).measurable
  | succ i ih => exact (ih.mono (F.mono (Nat.le_succ i)) le_rfl).max (hZ (i+1)).measurable

private theorem power_step (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b^(j+2)-a^(j+2) ≤ 2*b*(b^(j+1)-a^(j+1)) := by
  have h := mul_le_mul_of_nonneg_right (show a^(j+1) ≤ b*a^j by
    rw [pow_succ,mul_comm b]
    exact mul_le_mul_of_nonneg_left hab (pow_nonneg ha _)) (sub_nonneg.mpr hab)
  have h' : a^j*(b-a) ≤ b^(j+1)-a^(j+1) := by
    rw [pow_succ b j,pow_succ a j]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab j) (ha.trans hab)]
  have h'' := mul_le_mul_of_nonneg_left h' (ha.trans hab)
  rw [pow_succ b (j+1),pow_succ a (j+1)]
  nlinarith only [h,h'']

theorem moment_le (hZ : Submartingale Z F P) {B : ℝ} (hB : 0 ≤ B)
    (hZ0 : ∀ i ω, 0 ≤ Z i ω) (hZB : ∀ i ω, Z i ω ≤ B) (j n : ℕ) :
    (∫ ω, runMax Z (n+1) ω^(j+2) ∂P) ≤ 2^(j+2)*(∫ ω, Z n ω^(j+2) ∂P) := by
  let V := runMax Z
  let W (i : ℕ) (ω : Ω) := V (i+1) ω^(j+1)-V i ω^(j+1)
  have hV (i : ℕ) (ω : Ω) : 0 ≤ V i ω := runMax_nonneg Z i ω
  have hVB (i : ℕ) (ω : Ω) : V i ω ≤ B := by
    induction i with
    | zero => exact hB
    | succ i ih => exact max_le ih (hZB i ω)
  have hm (i : ℕ) : Measurable[F i] (V i) := by
    cases i with
    | zero => exact measurable_const
    | succ i => exact (runMax_measurable hZ.stronglyAdapted i).mono (F.mono (Nat.le_succ i)) le_rfl
  have hWm (i : ℕ) : StronglyMeasurable[F i] (W i) :=
    (((runMax_measurable hZ.stronglyAdapted i).pow_const (j+1)).sub ((hm i).pow_const (j+1))).stronglyMeasurable
  have hW (i : ℕ) (ω : Ω) : 0 ≤ W i ω :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hV i ω) (runMax_mono Z ω (Nat.le_succ i)) _)
  have hZlp (i : ℕ) : MemLp (Z i) ⊤ P := MemLp.of_bound
    (((hZ.stronglyAdapted i).mono (F.le i)).aestronglyMeasurable) B
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hZ0 i ω)] using hZB i ω)
  have hVlp (i : ℕ) : MemLp (V i) ⊤ P := MemLp.of_bound
    ((hm i).aestronglyMeasurable.mono (F.le i)) B
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hV i ω)] using hVB i ω)
  have hWlp (i : ℕ) : MemLp (W i) ⊤ P := (Power.boundedPow (hVlp (i+1)) _).sub
    (Power.boundedPow (hVlp i) _)
  have hstep (i : ℕ) (ω : Ω) :
      V (i+1) ω^(j+2)-V i ω^(j+2) ≤ 2*W i ω*Z i ω := by
    by_cases hi : V i ω ≤ Z i ω
    · have he : V (i+1) ω = Z i ω := max_eq_right hi
      have hs := power_step j (hV i ω) (runMax_mono Z ω (Nat.le_succ i))
      change _ ≤ 2*W i ω*Z i ω
      rw [← he]
      unfold W
      linarith only [hs]
    · have he : V (i+1) ω = V i ω := max_eq_left (le_of_not_ge hi)
      simp [W,he]
  have hi (i l : ℕ) : Integrable (fun ω => W i ω*Z l ω) P :=
    ((hWlp i).fun_mul (r := ⊤) (hZlp l)).integrable le_top
  have htest (i : ℕ) (hin : i ≤ n) :
      (∫ ω, W i ω*Z i ω ∂P) ≤ ∫ ω, W i ω*Z n ω ∂P := by
    rw [← integral_condExp (F.le i) (f := fun ω => W i ω*Z n ω)]
    apply integral_mono_ae (hi i i) integrable_condExp
    filter_upwards [hZ.ae_le_condExp hin,
      condExp_mul_of_stronglyMeasurable_left (hWm i) (hi i n) (hZ.integrable n)] with ω hn he
    exact (mul_le_mul_of_nonneg_left hn (hW i ω)).trans_eq he.symm
  have hmax : (∫ ω, V (n+1) ω^(j+2) ∂P) ≤ 2*(∫ ω, V (n+1) ω^(j+1)*Z n ω ∂P) := by
    have hsum (ω : Ω) : V (n+1) ω^(j+2) ≤ 2*∑ i ∈ range (n+1), W i ω*Z i ω := by
      have htel : (∑ i ∈ range (n+1), (V (i+1) ω^(j+2)-V i ω^(j+2))) =
          V (n+1) ω^(j+2) := by
        rw [sum_range_sub (fun i => V i ω^(j+2))]
        simp [V,runMax]
      rw [mul_sum,← htel]
      exact sum_le_sum fun i _ => (hstep i ω).trans_eq (by ring)
    have hsum' (ω : Ω) : (∑ i ∈ range (n+1), W i ω*Z n ω) = V (n+1) ω^(j+1)*Z n ω := by
      rw [← sum_mul]
      unfold W
      rw [sum_range_sub (fun i => V i ω^(j+1)),show V 0 ω = 0 from rfl,
        zero_pow (by omega : j+1 ≠ 0),sub_zero]
    calc
      _ ≤ 2*∑ i ∈ range (n+1), ∫ ω, W i ω*Z i ω ∂P := by
        have h := integral_mono ((Power.boundedPow (hVlp (n+1)) (j+2)).integrable le_top)
          ((integrable_finsetSum _ (fun i _ => hi i i)).const_mul 2) hsum
        simpa only [integral_const_mul,integral_finsetSum _ (fun i _ => hi i i)] using h
      _ ≤ 2*∑ i ∈ range (n+1), ∫ ω, W i ω*Z n ω ∂P :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i hh => htest i (Nat.le_of_lt_succ (mem_range.mp hh)))
          (by norm_num)
      _ = _ := by
        rw [← integral_finsetSum _ (fun i _ => hi i n)]
        simp_rw [hsum']
  have hprod : Integrable (fun ω => V (n+1) ω^(j+1)*Z n ω) P :=
    ((Power.boundedPow (hVlp (n+1)) _).fun_mul (r := ⊤) (hZlp n)).integrable le_top
  have hVp := (Power.boundedPow (hVlp (n+1)) (j+2)).integrable le_top
  have hZp := (Power.boundedPow (hZlp n) (j+2)).integrable le_top
  have hy := integral_mono (hprod.const_mul (((j:ℝ)+2)*2))
    ((hVp.const_mul ((j:ℝ)+1)).add (hZp.const_mul (2^(j+2)))) (fun ω => by
      have h := Prefix.young (j+1) (hV (n+1) ω) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hZ0 n ω))
      push_cast at h
      rw [mul_pow] at h
      simpa only [Pi.add_apply,mul_assoc,mul_left_comm (2:ℝ),add_assoc,one_add_one_eq_two] using h)
  rw [integral_const_mul] at hy
  have hs := integral_add (hVp.const_mul ((j:ℝ)+1)) (hZp.const_mul (2^(j+2)))
  rw [integral_const_mul,integral_const_mul] at hs
  have hy' := hy.trans_eq hs
  have hmul := mul_le_mul_of_nonneg_left hmax (show 0 ≤ (j:ℝ)+2 by positivity)
  change _ ≤ 2^(j+2)*(∫ ω, Z n ω^(j+2) ∂P)
  linarith only [hmul,hy']

section Martingale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : ℕ → Ω → E}

private theorem squaredNorm_submartingale (hX : Martingale X F P) {B : ℝ}
    (hXB : ∀ i ω, ‖X i ω‖ ≤ B) :
    Submartingale (fun i ω => ‖X i ω‖^2) F P := by
  have hi (i : ℕ) : Integrable (fun ω => ‖X i ω‖^2) P :=
    Integrable.of_bound (((hX.stronglyMeasurable i).mono (F.le i)).norm.measurable.pow_const 2).aestronglyMeasurable
      (B^2) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXB i ω) 2)
  refine ⟨fun i => (hX.stronglyAdapted i).norm.pow 2,?_,hi⟩
  intro i j hij
  have hj : Integrable (fun ω => ‖X j ω‖ ^ (2:ℝ)) P := by
    simpa only [Real.rpow_two] using hi j
  have h := _root_.Integrable.norm_condExp_rpow_le (m := F i) (by norm_num : (1:ℝ) ≤ 2) hj
  simp only [Real.rpow_two] at h
  filter_upwards [h,hX.condExp_ae_eq hij] with ω hw he
  simpa only [he] using hw

theorem discreteSquare_terminal_le (hX : Martingale X F P) {B : ℝ} (hB : 0 ≤ B)
    (hXB : ∀ i ω, ‖X i ω‖ ≤ B) (j n : ℕ) :
    (∫ ω, DiscreteSquare.energy X n ω^(j+2) ∂P) ≤
      (16*((j:ℝ)+2))^(j+2)*(∫ ω, (‖X n ω‖^2)^(j+2) ∂P) := by
  let Z := fun i ω => ‖X i ω‖^2
  let V := runMax Z (n+1)
  have hz := squaredNorm_submartingale hX hXB
  have hZ0 (i : ℕ) (ω : Ω) : 0 ≤ Z i ω := sq_nonneg _
  have hZB (i : ℕ) (ω : Ω) : Z i ω ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hXB i ω) 2
  have hVB (i : ℕ) (ω : Ω) : runMax Z i ω ≤ B^2 := by
    induction i with
    | zero => exact sq_nonneg _
    | succ i ih => exact max_le ih (hZB i ω)
  have hv : MemLp V ⊤ P := MemLp.of_bound
    ((runMax_measurable hz.stronglyAdapted n).aestronglyMeasurable.mono (F.le n)) (B^2)
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (runMax_nonneg Z _ _)]; exact hVB _ _)
  have h := DiscreteSquare.moment_le hX hB hXB j n hv (fun _ h ω => le_runMax Z h ω)
  refine h.trans ?_
  calc
    _ ≤ (8*((j:ℝ)+2))^(j+2) * (2^(j+2)*(∫ ω, Z n ω^(j+2) ∂P)) :=
      mul_le_mul_of_nonneg_left (moment_le hz (sq_nonneg _) hZ0 hZB j n) (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]; congr 1; ring

end Martingale

end
end SKSharp.LowerDoob
