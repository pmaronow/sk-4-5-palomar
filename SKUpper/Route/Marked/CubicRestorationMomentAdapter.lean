module
public import SKUpper.Route.Marked.CubicRestorationMoment
import all SKUpper.Route.Marked.CubicRestorationMoment
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private finite_arity_moment_bound center_at_root_or_supported from SKUpper.Route.Marked.CubicRestorationMoment
open private DecoratedTest AllowedLevel fourthCharge pairDefect from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

def FourthRestMomentBound (D : Trial) (t C : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ 16 → ∀ (H : HistoryTree k) (a b : Fin k),
    a ≠ b → (let z := pairMeet H.original (a,b); z = 0 ∨ z ∈ freeSupport D) →
    pairMeet H.original (a,b) ≠ 1 →
    originalTestValue D (sourceFace 0 t) H.original
      (fun σ => |sourceDefect D (pairMeet H.original (a,b)) (σ a) (σ b)| ^ 4) ≤
      C * restorationCharge D (pairMeet H.original (a,b))

theorem exists_fourthRestMomentBound (raw : RawPositiveComparisonV2Statement) (β : ℝ) (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      D.β = β → sourceTestDomain D K trial → ∀ t, FourthRestMomentBound D t C := by
  obtain ⟨C,hC,h⟩ := finite_arity_moment_bound raw β hβ 16
  refine ⟨C,hC,?_⟩
  intro D K trial hDb dom t k hk hSize H a b hab hs htop
  exact h D K trial hDb dom k hk hSize H (sourceFace 0 t) a b hab
    (center_at_root_or_supported D _ hs htop)

private theorem fourthRestMoment_decorated {D : Trial} {t C : ℝ} (h : FourthRestMomentBound D t C)
    (X : DecoratedTest D) (hSize : X.raw.arity ≤ 16) (ab : Fin X.raw.arity × Fin X.raw.arity)
    (hab : ab ∈ X.pairs)
    (hlevel : AllowedLevel D (fourthCharge D (pairMeet X.raw.history.original ab))
      (pairMeet X.raw.history.original ab)) :
    originalTestValue D (sourceFace 0 t) X.raw.history.original (fun σ => |pairDefect X.raw ab σ| ^ 4) ≤
      C * fourthCharge D (pairMeet X.raw.history.original ab) :=
  h X.raw.arity X.arity_pos hSize X.raw.history ab.1 ab.2 (X.distinct ab hab) (Or.inr hlevel.1) hlevel.2.1

end SKUpper.Route.MarkedHeat.CubicRestoration
