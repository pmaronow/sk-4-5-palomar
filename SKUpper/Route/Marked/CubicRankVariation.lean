module
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
public import SKUpper.Marked.ComparisonJetBound
public import SKUpper.Route.SplitIndependentRankKernel
import all SKUpper.Marked.GenealogySourceSectionAssembly
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat

open private abs_integral_probability_le from SKUpper.Marked.GenealogySourceSectionAssembly

theorem abs_splitEvaluationFor_of_occurrences {D : Trial} (X : SplitRawTreeTest D)
    (C : AddressedSource D X.history) (color : Fin 2) (full : Bool)
    (receive : List (SplitRawTreeTest D) → ℝ) (hx : 0 < X.arity) {M : ℝ} (hM : 0 ≤ M)
    (connected : ∀ u : WithinMove X.history.vertices X.arity,
      |receive [X.insert (u.apply C) color full]| ≤ M)
    (independent : ∀ w, |receive [X, splitIndependentRawTest D (C.independent w) color full]| ≤ M) :
    |splitEvaluationFor X C color full receive| ≤ (4*(X.arity:ℝ)^2+2*X.arity+1)*M := by
  unfold splitEvaluationFor
  apply Marked.abs_rankedSourceEvaluation_le _ _ hx _ M hM
  · intro i j
    dsimp only
    split_ifs with h
    · exact connected (.oldPair i j h)
    · simpa using hM
  · exact fun i a => connected (.oldFresh i a)
  · exact fun a b => connected (.separate a b)
  · exact fun a => connected (.same a)
  · exact fun a w => connected (.branch a w)
  · exact independent

theorem abs_splitSourceProduct_of_occurrences {D : Trial} (A : SourceChoices D)
    (color : Fin 2) (full : Bool) (xs : List (SplitRawTreeTest D))
    (receive : List (SplitRawTreeTest D) → ℝ) (K : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (size : ∀ X ∈ xs, 0 < X.arity ∧ X.arity ≤ K)
    (connected : ∀ pre X post, xs = pre ++ X :: post →
      ∀ u : WithinMove X.history.vertices X.arity,
        |receive (pre ++ X.insert (u.apply (A X.arity X.history)) color full :: post)| ≤ M)
    (independent : ∀ pre X post, xs = pre ++ X :: post → ∀ w,
      |receive (pre ++ X :: splitIndependentRawTest D ((A X.arity X.history).independent w)
        color full :: post)| ≤ M) :
    |splitSourceProduct A color full receive xs| ≤ xs.length * ((4*(K:ℝ)^2+2*K+1)*M) := by
  induction xs generalizing receive with
  | nil => simp [splitSourceProduct]
  | cons X xs ih =>
    obtain ⟨hpos,hK⟩ := size X (by simp)
    have head := abs_splitEvaluationFor_of_occurrences X (A X.arity X.history) color full
      (fun ys => receive (ys ++ xs)) hpos hM
      (fun u => connected [] X xs rfl u) (fun w => independent [] X xs rfl w)
    have head' : |splitEvaluationFor X (A X.arity X.history) color full
        (fun ys => receive (ys ++ xs))| ≤ (4*(K:ℝ)^2+2*K+1)*M := by
      refine head.trans (mul_le_mul_of_nonneg_right ?_ hM)
      have hle : (X.arity : ℝ) ≤ K := by exact_mod_cast hK
      gcongr
    have tail := ih (fun ys => receive (X :: ys)) (fun Y hy => size Y (by simp [hy]))
      (fun pre Y post eq u => connected (X::pre) Y post (congrArg (List.cons X) eq) u)
      (fun pre Y post eq w => independent (X::pre) Y post (congrArg (List.cons X) eq) w)
    rw [splitSourceProduct]
    refine (abs_add_le _ _).trans ((add_le_add head' tail).trans ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring_nf
    rfl

theorem abs_split_terminal_product {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (t : ℝ) (full : Bool)
    (xs : List (SplitRawTreeTest D)) {B : ℝ} (hB : 1 ≤ B)
    (bounds : ∀ X ∈ xs, (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B) :
    |splitSourceJet A t full [] xs| ≤ (B*B)^xs.length := by
  have oneValue {k : ℕ} (H : HistoryTree k) (P : SourceTest D k) (ζ : SourceParameters)
      (bound : ∀ σ, |P σ| ≤ B) : |originalTestValue D ζ H.original P| ≤ B := by
    let _ := (Marked.rawNormalizationV4 D K tag dom.2.1 dom.2.2 ζ).2
      H.original.depth H.original.level H.original.tree H.original.schedule.2.1
      H.original.schedule.1 H.original.schedule.2.2
    apply abs_integral_probability_le
    exact fun _ => bound _
  change |(xs.map (fun X => X.value t)).prod| ≤ _
  induction xs with
  | nil => simp
  | cons X xs ih =>
    obtain ⟨hs,hr⟩ := bounds X (by simp)
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',abs_mul]
    apply mul_le_mul _ (ih (fun Y hy => bounds Y (by simp [hy]))) (abs_nonneg _) (by positivity)
    rw [SplitRawTreeTest.value,abs_mul]
    exact mul_le_mul (oneValue _ _ _ hs) (oneValue _ _ _ hr) (abs_nonneg _) (by linarith)

end SKUpper.Route.MarkedHeat
