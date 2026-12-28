module
public import SX.Errors.Statements.Products

namespace SKSharp.Errors.Proofs

private lemma prod_abs_le_pow {ι : Type} (s : Finset ι) (a : ι → ℝ) (R : ℝ)
    (hR : ∀ i ∈ s, |a i| ≤ R) :
    |∏ i ∈ s, a i| ≤ R ^ s.card := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ s, |a i| ≤ ∏ i ∈ s, R := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hR
    _ = R ^ s.card := Finset.prod_const R

private lemma step_bound (a b A B ε R : ℝ) (n : ℕ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hb : |b| ≤ R) (hab : |a - b| ≤ ε) (hA : |A| ≤ R ^ n)
    (hAB : |A - B| ≤ (n:ℝ) * ε * R ^ n) :
    |a * A - b * B| ≤ ((n:ℝ) + 1) * ε * R ^ (n + 1) := by
  have hRn : 0 ≤ R ^ n := pow_nonneg (by linarith) n
  have h1 : |a - b| * |A| ≤ ε * R ^ n := mul_le_mul hab hA (abs_nonneg _) hε
  have h2 : |b| * |A - B| ≤ R * ((n:ℝ) * ε * R ^ n) :=
    mul_le_mul hb hAB (abs_nonneg _) (by linarith)
  have h3 : a * A - b * B = (a - b) * A + b * (A - B) := by ring
  have h4 : |a * A - b * B| ≤ |a - b| * |A| + |b| * |A - B| := by
    rw [h3]
    calc |(a - b) * A + b * (A - B)| ≤ |(a - b) * A| + |b * (A - B)| := abs_add_le _ _
      _ = |a - b| * |A| + |b| * |A - B| := by rw [abs_mul, abs_mul]
  have h5 : 0 ≤ ε * R ^ n * (R - 1) := mul_nonneg (mul_nonneg hε hRn) (by linarith)
  rw [pow_succ]
  nlinarith [h1, h2, h4, h5]

private lemma prod_diff_le {ι : Type} [DecidableEq ι] (a b : ι → ℝ) (R ε : ℝ) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (s : Finset ι) (ha : ∀ i ∈ s, |a i| ≤ R) (hb : ∀ i ∈ s, |b i| ≤ R)
    (hab : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * ε * R ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hA := prod_abs_le_pow s a R (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have key := step_bound (a k) (b k) (∏ i ∈ s, a i) (∏ i ∈ s, b i) ε R s.card hR hε
      (hb k (Finset.mem_insert_self k s))
      (hab k (Finset.mem_insert_self k s)) hA ih'
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    push_cast
    exact key

private theorem core_pointwise (j : ℕ) (u v : Fin j → ℝ) (ε M : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M)
    (hMpow : M ^ (2 * (j + 1)) = 1 + ∑ i, |u i| ^ (2 * (j + 1)))
    (huv : ∀ i, |u i - v i| ≤ ε) :
    (∏ i, u i) ^ 2 ≤ ((j:ℝ) + 1) ^ 2 * 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) ∧
    ((∏ i, u i) - ∏ i, v i) ^ 2 ≤
      ((j:ℝ) + 1) ^ 2 * 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) * ε ^ 2 := by
  have hS0 : 0 ≤ ∑ i, |u i| ^ (2 * (j + 1)) :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (abs_nonneg _) _)
  have hu_le : ∀ i, |u i| ≤ M := by
    intro i
    have h1 : |u i| ^ (2 * (j + 1)) ≤ ∑ k, |u k| ^ (2 * (j + 1)) :=
      Finset.single_le_sum (f := fun k => |u k| ^ (2 * (j + 1)))
        (fun k _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    have h2 : |u i| ^ (2 * (j + 1)) ≤ M ^ (2 * (j + 1)) := by rw [hMpow]; linarith
    exact le_of_pow_le_pow_left₀ (by omega) (by linarith) h2
  have hv_le : ∀ i, |v i| ≤ 2 * M := by
    intro i
    obtain ⟨h1, h1'⟩ := abs_le.mp (hu_le i)
    obtain ⟨h2, h2'⟩ := abs_le.mp (huv i)
    apply abs_le.mpr
    constructor <;> linarith
  have hP1 : |∏ i, u i| ≤ M ^ j := by
    have := prod_abs_le_pow Finset.univ u M (fun i _ => hu_le i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hPu : (∏ i, u i) ^ 2 ≤ M ^ (2 * (j + 1)) := by
    calc (∏ i, u i) ^ 2 = |∏ i, u i| ^ 2 := (sq_abs _).symm
      _ ≤ (M ^ j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP1 2
      _ = M ^ (j * 2) := by rw [← pow_mul]
      _ ≤ M ^ (2 * (j + 1)) := pow_le_pow_right₀ hM (by omega)
  have hK : (1:ℝ) ≤ ((j:ℝ) + 1) ^ 2 * 2 ^ (2 * (j + 1)) := by
    have h1 : (1:ℝ) ≤ ((j:ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); linarith)
    have h2 : (1:ℝ) ≤ 2 ^ (2 * (j + 1)) := one_le_pow₀ (by norm_num)
    nlinarith
  constructor
  · calc (∏ i, u i) ^ 2 ≤ M ^ (2 * (j + 1)) := hPu
      _ = 1 * (1 + ∑ i, |u i| ^ (2 * (j + 1))) := by rw [hMpow, one_mul]
      _ ≤ ((j:ℝ) + 1) ^ 2 * 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) :=
        mul_le_mul_of_nonneg_right hK (by linarith)
  · have hD : ((∏ i, u i) - ∏ i, v i) ^ 2 ≤ ((j:ℝ) * ε * (2 * M) ^ j) ^ 2 := by
      have hdiff := prod_diff_le u v (2 * M) ε (by linarith) hε0 Finset.univ
        (fun i _ => by linarith [hu_le i]) (fun i _ => hv_le i) (fun i _ => huv i)
      rw [Finset.card_univ, Fintype.card_fin] at hdiff
      calc ((∏ i, u i) - ∏ i, v i) ^ 2 = |(∏ i, u i) - ∏ i, v i| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hP2 : ((2 * M) ^ j) ^ 2 ≤ 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) := by
      have e1 : ((2 * M) ^ j) ^ 2 = 2 ^ (j * 2) * M ^ (j * 2) := by
        rw [← pow_mul, mul_pow]
      have e2 : (2:ℝ) ^ (j * 2) ≤ 2 ^ (2 * (j + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
      have e3 : M ^ (j * 2) ≤ M ^ (2 * (j + 1)) := pow_le_pow_right₀ hM (by omega)
      rw [e1]
      calc (2:ℝ) ^ (j * 2) * M ^ (j * 2)
          ≤ 2 ^ (2 * (j + 1)) * M ^ (j * 2) :=
            mul_le_mul_of_nonneg_right e2 (pow_nonneg (by linarith) _)
        _ ≤ 2 ^ (2 * (j + 1)) * M ^ (2 * (j + 1)) :=
            mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) := by rw [hMpow]
    have hjj : (j:ℝ) ^ 2 ≤ ((j:ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have hF : (j:ℝ) ^ 2 * ε ^ 2 * ((2 * M) ^ j) ^ 2 ≤
        ((j:ℝ) + 1) ^ 2 * ε ^ 2 * (2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hjj (sq_nonneg ε)) hP2 (by positivity)
        (by positivity)
    calc ((∏ i, u i) - ∏ i, v i) ^ 2 ≤ ((j:ℝ) * ε * (2 * M) ^ j) ^ 2 := hD
      _ = (j:ℝ) ^ 2 * ε ^ 2 * ((2 * M) ^ j) ^ 2 := by ring
      _ ≤ ((j:ℝ) + 1) ^ 2 * ε ^ 2 * (2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1)))) := hF
      _ = ((j:ℝ) + 1) ^ 2 * 2 ^ (2 * (j + 1)) * (1 + ∑ i, |u i| ^ (2 * (j + 1))) * ε ^ 2 := by
        ring

public theorem ProductPointwise : SKSharp.ErrProductPointwiseStatement := by
  intro j u v ε hε huv
  obtain ⟨hε0, hε1⟩ := Set.mem_Icc.mp hε
  have hS1 : (1:ℝ) ≤ 1 + ∑ i, |u i| ^ (2 * (j + 1)) := by
    have : 0 ≤ ∑ i, |u i| ^ (2 * (j + 1)) :=
      Finset.sum_nonneg (fun i _ => pow_nonneg (abs_nonneg _) _)
    linarith
  obtain ⟨M, hM, hMpow⟩ : ∃ M : ℝ, 1 ≤ M ∧ M ^ (2 * (j + 1)) = 1 + ∑ i, |u i| ^ (2 * (j + 1)) :=
    ⟨(1 + ∑ i, |u i| ^ (2 * (j + 1))) ^ (((2 * (j + 1) : ℕ) : ℝ)⁻¹),
      Real.one_le_rpow hS1 (by positivity),
      Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  exact core_pointwise j u v ε M hε0 hε1 hM hMpow huv

end SKSharp.Errors.Proofs
