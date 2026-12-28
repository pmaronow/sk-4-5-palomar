module
public import HeatNamedReadout
public import HeatMarkedActual

@[expose] public section

open Multiset Set
open scoped Topology Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper SpinGlass.Targets MarkedNames SKRow.Schedule CompactShape

variable {O : Type} [Fintype O] {n : ℕ}

def compactRestPair (α : ℝ) (g : ℝ → ℝ) (i : ℕ) (T : CompactTree (Name O))
    (z : Name O → Configuration n) : ℝ :=
  if T.shareLeaf (mark i false) (mark i true) then 0 else (α/2) *
    (overlap n (z (mark i false)) (z (mark i true)) - g (T.sharedLevel (mark i false) (mark i true)))

def compactRestPart (α : ℝ) (g : ℝ → ℝ) (F : (O → Configuration n) → ℝ) (A : Cavity.Labels)
    (T : CompactTree (Name O)) (z : Name O → Configuration n) : ℝ :=
  F (fun o => z (.inl o)) * ∏ i ∈ A, compactRestPair α g i T z

def fullObservable (α : ℝ) (g : ℝ → ℝ) (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (b : Bool) (A U : Cavity.Labels) : EndpointObservable (n+1) (Name O) :=
  fun t q σ =>
    compactRestPart α g F A (realize t q) (fun x => SKRow.restConfiguration (readName t σ x)) *
      lastPart L b U (fun x => readName t σ x (Fin.last n))

def scalarObservable (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels) : EndpointObservable 1 (Name O) :=
  fun t _ σ => lastPart L b U (fun x => readName t σ x 0)

omit [Fintype O] in
theorem continuous_compactRestPair {g : ℝ → ℝ} (hg : Continuous g) (α : ℝ) (i : ℕ)
    (t : CompactShape (Name O)) (z : Name O → Configuration n) :
    Continuous (fun q => compactRestPair α g i (realize t q) z) := by
  simp only [compactRestPair,shareLeaf_realize]
  by_cases h : coincide (mark i false) (mark i true) t
  · simp only [h,ite_true]; exact continuous_const
  · simp only [h,ite_false]
    exact (continuous_const.sub (hg.comp (continuous_subtype_val.comp (continuous_sharedLevel _ _ t)))).const_mul _

omit [Fintype O] in
theorem continuous_fullObservable (α : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool) (A U : Cavity.Labels)
    (t : CompactShape (Name O)) (σ : Outcome (Configuration (n+1)) t) :
    Continuous (fun q => fullObservable α g F L b A U t q σ) := by
  unfold fullObservable compactRestPart
  exact (continuous_const.mul (continuous_finsetProd _ (fun i _ => continuous_compactRestPair hg α i t _))).mul continuous_const

omit [Fintype O] in
theorem continuous_scalarObservable (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels)
    (t : CompactShape (Name O)) (σ : Outcome (Configuration 1) t) :
    Continuous (fun q => scalarObservable L b U t q σ) := continuous_const

end
end SKSharp.Heat
