module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Low
open scoped Classical

private theorem abs_overlap_le (N : ℕ) (σ τ : Fin N → Bool) :
    |overlap N σ τ| ≤ 1 := by
  unfold overlap
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hN : (0:ℝ) < N := by exact_mod_cast h
    have hsum : |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)| ≤ N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hN)]
    calc 1 / (N:ℝ) * |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)|
        ≤ 1 / (N:ℝ) * N := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp

private theorem overlap_perm (N : ℕ) (π : Equiv.Perm (Fin N)) (a b : Fin N → Bool) :
    overlap N (siteSpinPermutation π a) (siteSpinPermutation π b) = overlap N a b := by
  unfold overlap
  congr 1
  exact Equiv.sum_comp π (fun i => Paper.spinSign (a i) * Paper.spinSign (b i))

private theorem abs_vectorMeanOverlap_le (n : ℕ) (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) :
    |QuantitativeFollowup.vectorMeanOverlap (n := n) μ β t a ht q| ≤ 1 := by
  have := vectorMeasureDisorderTilt_probability (n := n) μ β t a ht
  have hI : ∀ l : Fin n, 0 ≤ ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a :=
    fun l => integral_nonneg fun _ => sq_nonneg _
  have hI1 : ∀ l : Fin n, ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a ≤ 1 := by
    intro l
    have hb : ∀ sample, ‖(vectorMeasureSpinMean μ β t ht q sample l)^2‖ ≤ 1 := by
      intro sample
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (vectorMeasureSpinMean_component_bound μ β t ht q sample l)
    have h := norm_integral_le_of_norm_le_const (μ := vectorMeasureDisorderTilt (n := n) μ β t a)
      (f := fun sample => (vectorMeasureSpinMean μ β t ht q sample l)^2) (C := 1)
      (Filter.Eventually.of_forall hb)
    have h1 : (vectorMeasureDisorderTilt (n := n) μ β t a).real univ = 1 := by simp
    rw [h1, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  unfold QuantitativeFollowup.vectorMeanOverlap
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set I : Fin n → ℝ := fun l => ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a with hIdef
  have hS0 : 0 ≤ ∑ l, I l := Finset.sum_nonneg fun l _ => hI l
  have hS1 : ∑ l, I l ≤ n := by
    calc ∑ l, I l ≤ ∑ _l : Fin n, (1:ℝ) := Finset.sum_le_sum fun l _ => hI1 l
      _ = n := by simp
  rw [abs_div, abs_of_nonneg hS0, abs_of_pos hn', div_le_one hn']
  exact hS1

private theorem abs_namedEval_le {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (f : (X → Fin n → Bool) → ℝ)
    (C : ℝ) (hf : ∀ w, |f w| ≤ C) : |T.namedEval D μ s f| ≤ C := by
  show |∫ σ, f (CompactShape.readName (CompactShape.shapeOf T).1 σ)
    ∂CompactShape.spinLaw D μ s (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2| ≤ C
  have := CompactShape.spinLaw_probability D μ s (CompactShape.shapeOf T).1
    (CompactShape.shapeOf T).2
  have h1 : (CompactShape.spinLaw D μ s (CompactShape.shapeOf T).1
      (CompactShape.shapeOf T).2).real univ = 1 := by simp
  have h := norm_integral_le_of_norm_le_const
    (μ := CompactShape.spinLaw D μ s (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2)
    (C := C)
    (f := fun σ => f (CompactShape.readName (CompactShape.shapeOf T).1 σ))
    (Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hf _)
  rw [h1, mul_one, Real.norm_eq_abs] at h
  exact h

public theorem Cast : SKSharp.Low.CastStatement := by
  intro P X
  have hNpos : 0 < X.D.N := by rw [X.hN]; have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega

  have hign : ∀ (s : List Bool) (x : ℝ),
      IgnoresMovingPair (D := X.D) (X.test s x) (none, false) (none, true) := by
    intro s
    induction s with
    | nil => intro x z z' _; rfl
    | cons e s ih =>
      intro x z z' hz
      have hp : ∀ o : SKSharp.JointName s.length, o ≠ (none, false) → o ≠ (none, true) →
          SKSharp.Low.Sample.prev z o = SKSharp.Low.Sample.prev z' o := by
        rintro ⟨a, b⟩ h1 h2
        show z (a.map Fin.castSucc, b) = z' (a.map Fin.castSucc, b)
        apply hz
        · cases a with
          | none => cases b <;> simp_all
          | some i => simp
        · cases a with
          | none => cases b <;> simp_all
          | some i => simp
      have h1 := ih x (SKSharp.Low.Sample.prev z) (SKSharp.Low.Sample.prev z') hp
      have h2 : z (some (Fin.last s.length), false) = z' (some (Fin.last s.length), false) :=
        hz _ (by simp) (by simp)
      have h3 : z (some (Fin.last s.length), true) = z' (some (Fin.last s.length), true) :=
        hz _ (by simp) (by simp)
      show X.extend s e x (X.test s x) z - X.average s e x (X.extend s e x (X.test s x)) =
        X.extend s e x (X.test s x) z' - X.average s e x (X.extend s e x (X.test s x))
      simp only [SKSharp.Low.Sample.extend, h1, h2, h3]

  have hcast : ∀ (s : List Bool) (x : ℝ) (w : SKSharp.JointName s.length → Fin X.D.N → Bool),
      X.atSize (X.n - 1 + 1) s x (fun o => CompactRow.castConfiguration hN (w o))
        = X.test s x w := by
    intro s
    induction s with
    | nil => intro x w; rfl
    | cons e s ih =>
      intro x w
      simp only [SKSharp.Low.Sample.atSize, SKSharp.Low.Sample.test,
        SKSharp.Low.Sample.extend, CompactRow.overlap_cast]
      congr 1
      congr 1
      exact ih x (SKSharp.Low.Sample.prev w)

  have hinv : ∀ (s : List Bool) (x : ℝ) (π : Equiv.Perm (Fin (X.n - 1 + 1)))
      (w : SKSharp.JointName s.length → Fin (X.n - 1 + 1) → Bool),
      X.atSize (X.n - 1 + 1) s x (fun o => siteSpinPermutation π (w o))
        = X.atSize (X.n - 1 + 1) s x w := by
    intro s
    induction s with
    | nil => intro x π w; rfl
    | cons e s ih =>
      intro x π w
      simp only [SKSharp.Low.Sample.atSize, overlap_perm]
      congr 1
      congr 1
      exact ih x π (SKSharp.Low.Sample.prev w)

  have hbound : ∀ s : List Bool, ∃ M : ℝ,
      ∀ (x : ℝ) (w : SKSharp.JointName s.length → Fin X.D.N → Bool), |X.test s x w| ≤ M := by
    intro s
    induction s with
    | nil => exact ⟨1, fun x w => by simp [SKSharp.Low.Sample.test]⟩
    | cons e s ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨4 * |M| * |(X.width s)⁻¹|, fun x w => ?_⟩
      have hc : |expectedSelfOverlap X.D (X.mark s e x)| ≤ 1 := by
        unfold expectedSelfOverlap
        exact abs_vectorMeanOverlap_le X.D.N hNpos _ _ _ _ _ _
      have hg : ∀ w' : SKSharp.JointName (s.length + 1) → Fin X.D.N → Bool,
          |(overlap X.D.N (w' (some (Fin.last s.length), false))
              (w' (some (Fin.last s.length), true))
            - expectedSelfOverlap X.D (X.mark s e x)) / X.width s|
            ≤ 2 * |(X.width s)⁻¹| := by
        intro w'
        rw [div_eq_mul_inv, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc _ ≤ |overlap X.D.N (w' (some (Fin.last s.length), false))
                (w' (some (Fin.last s.length), true))|
              + |expectedSelfOverlap X.D (X.mark s e x)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_overlap_le _ _ _) hc
          _ = 2 := by norm_num
      have hF : ∀ w' : SKSharp.JointName (s.length + 1) → Fin X.D.N → Bool,
          |X.extend s e x (X.test s x) w'| ≤ |M| * (2 * |(X.width s)⁻¹|) := by
        intro w'
        unfold SKSharp.Low.Sample.extend
        rw [abs_mul]
        exact mul_le_mul ((hM x (SKSharp.Low.Sample.prev w')).trans (le_abs_self M))
          (hg w') (abs_nonneg _) (abs_nonneg _)
      have havg : |X.average s e x (X.extend s e x (X.test s x))|
          ≤ |M| * (2 * |(X.width s)⁻¹|) := by
        unfold SKSharp.Low.Sample.average SKSharp.jointExpect
        exact abs_namedEval_le _ _ _ _ _ _ (fun w' => hF _)
      have hsplit : X.test (e :: s) x w
          = X.extend s e x (X.test s x) w - X.average s e x (X.extend s e x (X.test s x)) := rfl
      rw [hsplit]
      calc |X.extend s e x (X.test s x) w - X.average s e x (X.extend s e x (X.test s x))|
          ≤ |X.extend s e x (X.test s x) w|
            + |X.average s e x (X.extend s e x (X.test s x))| := abs_sub _ _
        _ ≤ |M| * (2 * |(X.width s)⁻¹|) + |M| * (2 * |(X.width s)⁻¹|) :=
            add_le_add (hF w) havg
        _ = 4 * |M| * |(X.width s)⁻¹| := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro s x; exact hign s x
  · intro s x
    refine ⟨?_, ?_⟩
    · intro w; exact hcast s x w
    · intro π w; exact hinv s x π w
  · intro s; exact hbound s

end SKSharp.Lower.Proofs
