module
public import SX.Errors.Statements.Products
public import SitesListCombined

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Spine Heat.CompactRow Heat.Sites Heat.MarkedNames Cavity

def ErrMonomialStatement : Prop :=
  ∀ (j : ℕ) (v : Fin j → ℝ), |∏ i, v i| ≤ 1 + ∑ i, |v i|^j

def ErrSingleDominationStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    (∀ q, freeMeasure D {q} = 0) →
    ∀ (O : Type) [Fintype O] (T : CompactTree (Name O)),
    T.labels = (active ∅).val → T.orderedForks → T.occupied →
    ∀ (j i k : ℕ) (A : ℝ) (H : (O → Configuration n) → ℝ)
      (M : Fin j → (O → Configuration n) → ℝ),
    0 ≤ A → (∀ z, |H z| ≤ A * (1 + ∑ r, |M r z|)) →
    let Q := ofTrial D hn ht hc
    singlePrice D Q H T i k ≤ A * (singlePrice D Q (fun _ => 1) T i k +
      ∑ r, singlePrice D Q (M r) T i k)

def ErrSinglePriceStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    (∀ q, freeMeasure D {q} = 0) →
    ∀ (O : Type) [Fintype O] (T : CompactTree (Name O)),
    T.labels = (active ∅).val → T.orderedForks → T.occupied →
    ∀ (j i k : ℕ) (a b : Fin j → O) (u : Fin j → Level) (w : Fin j → ℝ),
    (∀ r, 0 < w r) →
    let Q := ofTrial D hn ht hc
    let F := fun z : O → Configuration n =>
      ∏ r, (overlap n (z (a r)) (z (b r)) - Q.center (u r))/w r
    singlePrice D Q F T i k ≤ singlePrice D Q (fun _ => 1) T i k +
      ∑ r, singlePrice D Q (localOldRestPower Q (u r) (w r) j (a r) (b r)) T i k

def ErrSiteSplitStatement : Prop :=
  ∀ (n : ℕ) (Q : CompactRow n) (μ : Paper.ParisiMeasure) (O : Type) [Fintype O]
    (T : CompactTree (Name O)) (F : (O → Configuration n) → ℝ)
    (G : (O → Configuration (n+1)) → ℝ),
    siteError Q μ F G T =
      original Q μ (fun z => |G z - F (SKRow.restConfiguration ∘ z)|) T +
        Q.alpha/(n+1:ℝ) * original Q μ (fun z => |G z|) T

def ErrOriginalSquareStatement : Prop :=
  ∀ (n : ℕ) (Q : CompactRow n) (μ : Paper.ParisiMeasure) (O : Type) [Fintype O]
    (T : CompactTree (Name O)) (G : (O → Configuration (n+1)) → ℝ) (B : ℝ),
    original Q μ (fun z => (G z)^2) T ≤ B →
    original Q μ (fun z => |G z|) T ≤ Real.sqrt B

def ErrUnscaledSiteStatement : Prop :=
  ∀ (n : ℕ) (Q : CompactRow n) (μ : Paper.ParisiMeasure) (O : Type) [Fintype O]
    (T : CompactTree (Name O)) (F : (O → Configuration n) → ℝ)
    (G : (O → Configuration (n+1)) → ℝ) (B E : ℝ),
    original Q μ (fun z => (G z)^2) T ≤ B →
    original Q μ (fun z => (G z - F (SKRow.restConfiguration ∘ z))^2) T ≤ E →
    siteError Q μ F G T ≤ Real.sqrt E + Q.alpha/(n+1:ℝ) * Real.sqrt B

def ErrRestorationTestStatement : Prop := ErrSinglePriceStatement ∧ ErrUnscaledSiteStatement

end
end SKSharp
