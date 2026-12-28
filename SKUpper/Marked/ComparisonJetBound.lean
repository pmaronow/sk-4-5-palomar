module
public import SKUpper.Marked.ComparisonJetMass
public import SKUpper.Marked.ComparisonJetPair

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SKUpper.Marked
open QuantitativePaper

def rawTestArity {D : Trial} (xs : List (RawTreeTest D)) : ℕ :=
  (xs.map RawTreeTest.arity).sum

def rawTestsBounded {D : Trial} (B : ℝ) (xs : List (RawTreeTest D)) : Prop :=
  ∀ X ∈ xs, 0 < X.arity ∧ ∀ σ, |X.test σ| ≤ B

@[simp] theorem rawTestArity_append {D : Trial} (xs ys : List (RawTreeTest D)) :
    rawTestArity (xs ++ ys) = rawTestArity xs + rawTestArity ys := by
  simp [rawTestArity, List.sum_append]

@[simp] theorem rawTestArity_cons {D : Trial} (X : RawTreeTest D)
    (xs : List (RawTreeTest D)) : rawTestArity (X::xs) = X.arity + rawTestArity xs := by
  simp [rawTestArity]

theorem rawTestsBounded_mono {D : Trial} {B C : ℝ} {xs : List (RawTreeTest D)}
    (hxs : rawTestsBounded B xs) (hBC : B ≤ C) : rawTestsBounded C xs :=
  fun X hX => ⟨(hxs X hX).1, fun σ => ((hxs X hX).2 σ).trans hBC⟩

theorem length_le_rawTestArity {D : Trial} {B : ℝ} {xs : List (RawTreeTest D)}
    (hxs : rawTestsBounded B xs) : xs.length ≤ rawTestArity xs := by
  induction xs with
  | nil => simp [rawTestArity]
  | cons X xs IH =>
    have hX := (hxs X (by simp)).1
    have ht := IH (fun Y hY => hxs Y (by simp [hY]))
    simp only [List.length_cons, rawTestArity_cons]
    omega

private theorem rawTestsBounded_append {D : Trial} {B : ℝ}
    {xs ys : List (RawTreeTest D)} (hxs : rawTestsBounded B xs) (hys : rawTestsBounded B ys) :
    rawTestsBounded B (xs ++ ys) := by
  intro X hX
  rcases List.mem_append.mp hX with hx | hy
  · exact hxs X hx
  · exact hys X hy

private theorem insert_bound {D : Trial} (X : RawTreeTest D) (B : ℝ)
    (hX : ∀ σ, |X.test σ| ≤ B) (A : AddressedAppend X.history) (color : Fin 2) :
    ∀ σ, |(X.insert A (sourcePairTest D color (sourceDefect D))).test σ| ≤ 2*B := by
  intro σ
  simp only [RawTreeTest.insert, insertedTest, abs_mul]
  have hl := hX (σ ∘ A.keep.spin)
  have hr := abs_sourcePairTest_le D color
    (meetLevel A.after.original.level (A.after.original.labels A.first)
      (A.after.original.labels A.second)) (σ A.first) (σ A.second)
  exact (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq (mul_comm _ _)

theorem abs_sourceEvaluationFor_le {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (color : Fin 2) (B M : ℝ)
    (hB : 1 ≤ B) (hM : 0 ≤ M) (hX : 0 < X.arity) (hXB : ∀ σ, |X.test σ| ≤ B)
    (receive : List (RawTreeTest D) → ℝ)
    (hrec : ∀ ys, rawTestArity ys ≤ X.arity+2 → rawTestsBounded (2*B) ys → |receive ys| ≤ M) :
    |sourceEvaluationFor X A (sourcePairTest D color (sourceDefect D)) receive| ≤
      (4*(X.arity:ℝ)^2+2*(X.arity:ℝ)+1)*M := by
  let F := sourcePairTest D color (sourceDefect D)
  have ins (A' : AddressedAppend X.history) : |receive [X.insert A' F]| ≤ M := by
    have hb := addressedAppend_arity_bounds A'
    apply hrec _
    · simpa [rawTestArity, RawTreeTest.insert] using hb.2
    · intro Y hy
      have hEq : Y = X.insert A' F := by simpa only [List.mem_singleton] using hy
      subst Y
      exact ⟨hX.trans_le hb.1, insert_bound X B hXB A' color⟩
  have indep (w : ℝ) : |receive [X, rawIndependentTest D (A.independent w) F]| ≤ M := by
    apply hrec _
    · simp [rawTestArity, rawIndependentTest]
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY
      · exact ⟨hX, fun σ => (hXB σ).trans (by linarith)⟩
      · have he : Y = rawIndependentTest D (A.independent w) F := by
          simpa only [List.mem_singleton] using hY
        subst Y
        simp only [rawIndependentTest]
        constructor
        · decide
        · intro σ
          have hp := abs_sourcePairTest_le D color
            (meetLevel (A.independent w).original.level
              ((A.independent w).original.labels 0) ((A.independent w).original.labels 1))
            (σ 0) (σ 1)
          exact hp.trans (by linarith)
  unfold sourceEvaluationFor
  apply abs_rankedSourceEvaluation_le _ _ hX _ M hM <;> dsimp only
  · intro i j
    split_ifs
    · exact ins _
    · simpa using hM
  · exact fun i b => ins _
  · exact fun a b => ins _
  · exact fun a => ins _
  · exact fun a w => ins _
  · exact indep

theorem abs_differentiateSourceProduct_le {D : Trial} (A : SourceChoices D)
    (color : Fin 2) (xs : List (RawTreeTest D)) (K : ℕ) (B M : ℝ)
    (hB : 1 ≤ B) (hM : 0 ≤ M) (hK : rawTestArity xs ≤ K) (hx : rawTestsBounded B xs)
    (receive : List (RawTreeTest D) → ℝ)
    (hrec : ∀ ys, rawTestArity ys ≤ rawTestArity xs+2 → rawTestsBounded (2*B) ys → |receive ys| ≤ M) :
    |differentiateSourceProduct A color receive xs| ≤
      (xs.length:ℝ)*((4*(K:ℝ)^2+2*(K:ℝ)+1)*M) := by
  induction xs generalizing receive with
  | nil => simp [differentiateSourceProduct]
  | cons X xs IH =>
    have hX := hx X (by simp)
    have hxs : rawTestsBounded B xs := fun Y hY => hx Y (by simp [hY])
    have hKX : X.arity ≤ K := by
      simp only [rawTestArity_cons] at hK
      omega
    have hKxs : rawTestArity xs ≤ K := by
      simp only [rawTestArity_cons] at hK
      omega
    have hBC : B ≤ 2*B := by linarith
    have hhead := abs_sourceEvaluationFor_le X (A X.arity X.history) color B M hB hM
      hX.1 hX.2 (fun ys => receive (ys++xs)) (by
        intro ys hy hyB
        apply hrec
        · simp only [rawTestArity_append, rawTestArity_cons]
          omega
        · exact rawTestsBounded_append hyB (rawTestsBounded_mono hxs hBC))
    have hhead' : |sourceEvaluationFor X (A X.arity X.history)
        (sourcePairTest D color (sourceDefect D)) (fun Ys => receive (Ys ++ xs))| ≤
        (4*(K:ℝ)^2+2*(K:ℝ)+1)*M := by
      refine hhead.trans (mul_le_mul_of_nonneg_right ?_ hM)
      have hle : (X.arity:ℝ) ≤ K := by exact_mod_cast hKX
      gcongr
    have htail := IH hKxs hxs (fun ys => receive (X::ys)) (by
      intro ys hy hyB
      apply hrec
      · simp only [rawTestArity_cons]
        omega
      · intro Y hY
        rcases List.mem_cons.mp hY with rfl | hY
        · exact ⟨hX.1, fun σ => (hX.2 σ).trans hBC⟩
        · exact hyB Y hY)
    rw [differentiateSourceProduct]
    refine (abs_add_le _ _).trans ((add_le_add hhead' htail).trans ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring_nf
    rfl

def sourceJetEnvelope (D : Trial) : ℕ → ℕ → ℝ → ℝ
  | 0, K, B => B^K
  | n+1, K, B => |incidentVariance D/2| * (K:ℝ) *
      (4*(K:ℝ)^2+2*(K:ℝ)+1) * sourceJetEnvelope D n (K+2) (2*B)

theorem sourceJetEnvelope_nonneg (D : Trial) (n K : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ sourceJetEnvelope D n K B := by
  induction n generalizing K B with
  | zero => simp [sourceJetEnvelope, pow_nonneg hB]
  | succ n IH =>
    unfold sourceJetEnvelope
    exact mul_nonneg (by positivity) (IH _ (by positivity))

theorem abs_sourceJet_le {D : Trial} (A : SourceChoices D) (ζ : SourceParameters)
    (moves : List (Fin 2)) (xs : List (RawTreeTest D)) (K : ℕ) (B : ℝ)
    (hB : 1 ≤ B) (hK : rawTestArity xs ≤ K) (hxs : rawTestsBounded B xs)
    (hlaw : ∀ (k : ℕ) (H : HistoryTree k), IsProbabilityMeasure
      (rawLaw (twoProbeRow D ζ) H.original.level H.original.tree)) :
    |sourceJet A ζ moves xs| ≤ sourceJetEnvelope D moves.length K B := by
  induction moves generalizing xs K B with
  | nil =>
    have hBX (X : RawTreeTest D) (hX : ∀ σ, |X.test σ| ≤ B) : |X.value ζ| ≤ B := by
      let _ := hlaw X.arity X.history
      unfold RawTreeTest.value originalTestValue
      let P := rawLaw (twoProbeRow D ζ) X.history.original.level X.history.original.tree
      let F := fun y : RowRecord ((D.N-1)+2) X.arity X.history =>
        X.test (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2))
          (S := Configuration ((D.N-1)+2)) (X.history.original.labels i) y.2)
      have hm := norm_integral_le_of_norm_le_const (μ := P) (f := F) (C := B)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact hX _)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hm
    have hp (ys : List (RawTreeTest D)) (hy : rawTestsBounded B ys) :
        |(ys.map (fun X => X.value ζ)).prod| ≤ B^ys.length := by
      induction ys with
      | nil => simp
      | cons X ys IHy =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ']
        exact mul_le_mul (hBX X (hy X (by simp)).2)
          (IHy (fun Y hY => hy Y (by simp [hY]))) (abs_nonneg _) (by linarith)
    exact (hp xs hxs).trans (pow_le_pow_right₀ hB ((length_le_rawTestArity hxs).trans hK))
  | cons color moves IH =>
    let M := sourceJetEnvelope D moves.length (K+2) (2*B)
    have hM : 0 ≤ M := sourceJetEnvelope_nonneg _ _ _ (by linarith)
    have hpay := abs_differentiateSourceProduct_le A color xs K B M hB hM hK hxs
      (sourceJet A ζ moves) (fun ys hy htest => IH ys (K+2) (2*B) (by linarith)
        (hy.trans (Nat.add_le_add_right hK 2)) htest)
    simp only [sourceJet, sourceJetEnvelope, List.length_cons, abs_mul]
    have hlength : (xs.length : ℝ) ≤ (K:ℝ) := by
      exact_mod_cast (length_le_rawTestArity hxs).trans hK
    calc
      _ ≤ |incidentVariance D/2| *
        ((K:ℝ)*((4*(K:ℝ)^2+2*(K:ℝ)+1)*M)) :=
        mul_le_mul_of_nonneg_left (hpay.trans (mul_le_mul_of_nonneg_right hlength (by positivity)))
          (abs_nonneg _)
      _ = _ := by simp only [M]; ring

end SKUpper.Marked
