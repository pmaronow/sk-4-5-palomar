module
public import SKUpper.Assemblies.VI.ReservedClassSevenMomentSplitV2
public import SKUpper.Statements.VI.ReservedClassSevenRankIntegrabilityV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace SKUpper

private theorem reservedNestedIntegral_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : α → Measure β) (F G : α → β → ℝ)
    (hF : (∀ᵐ a ∂μ, Integrable (F a) (ν a)) ∧ Integrable (fun a => ∫ b, F a b ∂ν a) μ)
    (hG : (∀ᵐ a ∂μ, Integrable (G a) (ν a)) ∧ Integrable (fun a => ∫ b, G a b ∂ν a) μ) :
    (∫ a, (∫ b, F a b + G a b ∂ν a) ∂μ) =
      (∫ a, (∫ b, F a b ∂ν a) ∂μ) + (∫ a, (∫ b, G a b ∂ν a) ∂μ) := by
  calc
    _ = ∫ a, (∫ b, F a b ∂ν a) + (∫ b, G a b ∂ν a) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.1, hG.1] with a f g
      exact integral_add f g
    _ = _ := integral_add hF.2 hG.2

theorem reservedWithinMoveIntegral_addV2 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F G : WithinMove H.vertices k → ℝ)
    (hF : ReservedWithinMoveIntegrableV2 (D := D) H F)
    (hG : ReservedWithinMoveIntegrableV2 (D := D) H G) :
    withinMoveIntegral (D := D) H (fun u => F u + G u) =
      withinMoveIntegral (D := D) H F + withinMoveIntegral (D := D) H G := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hold (i j : Fin k) :
      (if i = j then 0 else if hij : i ≠ j then F (.oldPair i j hij) + G (.oldPair i j hij) else 0) =
        (if i = j then 0 else if hij : i ≠ j then F (.oldPair i j hij) else 0) +
        (if i = j then 0 else if hij : i ≠ j then G (.oldPair i j hij) else 0) := by
    by_cases h : i = j <;> simp [h]
  have hFresh (i : Fin k) : (∫ b, F (.oldFresh i b) + G (.oldFresh i b) ∂ω) =
      (∫ b, F (.oldFresh i b) ∂ω) + ∫ b, G (.oldFresh i b) ∂ω :=
    integral_add (hF.1 i) (hG.1 i)
  have hSep := reservedNestedIntegral_add ω (fun _ => ω)
    (fun a b => F (.separate a b)) (fun a b => G (.separate a b)) hF.2.1 hG.2.1
  have hSame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * (F (.same a) + G (.same a)) ∂ω) =
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂ω) +
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂ω := by
    simp only [mul_add]
    exact integral_add hF.2.2.1 hG.2.2.1
  have hBranch := reservedNestedIntegral_add ω ν (fun a w => F (.branch a w))
    (fun a w => G (.branch a w)) hF.2.2.2 hG.2.2.2
  dsimp only [ω, ν] at hFresh hSep hSame hBranch
  dsimp only [withinMoveIntegral, rankedSourceEvaluation]
  simp only [hold, hFresh, hSep, hSame, hBranch, integral_zero, mul_zero, add_zero, Finset.sum_add_distrib]
  ring

def ReservedClassSevenFreshOnV2 {D : Trial} (q : Level) (a : ℝ) (A : ConnectedAppends D 4) : Prop :=
  ∀ u v (originalFirst : Bool),
    let X := A.summand u v
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    componentClass true O Q .prefix .prefix .whole = some 6 →
    (if originalFirst then !isDrawn O else !isDrawn Q) →
    ∀ part, ReservedClassSevenMomentOnV2 (D := D) q a X originalFirst part

theorem reservedClassSevenValueSplitV2 (D : Trial) (q : Level) (a : ℝ)
    (A : ConnectedAppends D 4) (strict : Bool) (moments : ReservedClassSevenFreshOnV2 q a A)
    (ranks : ReservedClassSevenRankIntegrableOnV2 q a A) :
    componentClassValueWith D q A strict 6 =
      reservedReplacementWith D q a A false + reservedReplacementWith D q a A true := by
  let F := reservedClassSevenRankPayoffV2 q a A false
  let G := reservedClassSevenRankPayoffV2 q a A true
  have hInner (u : A.FirstChoice) : withinMoveIntegral (D := D) (u.apply A.first).after (fun v => F u v + G u v) =
      withinMoveIntegral (D := D) (u.apply A.first).after (F u) +
      withinMoveIntegral (D := D) (u.apply A.first).after (G u) :=
    reservedWithinMoveIntegral_addV2 _ _ _ ((ranks false).1 u) ((ranks true).1 u)
  have hOuter : A.integral (fun u v => F u v + G u v) = A.integral F + A.integral G := by
    unfold ConnectedAppends.integral
    simp_rw [hInner]
    exact reservedWithinMoveIntegral_addV2 _ _ _ (ranks false).2 (ranks true).2
  have hClass : componentClassValueWith D q A strict 6 =
      sourcePrefactor D true * A.integral (fun u v => F u v + G u v) := by
    unfold componentClassValueWith
    congr 1
    apply congrArg A.integral
    funext u v
    dsimp only
    rw [reservedClassSevenPhysicalParts_splitV2 q a strict (A.summand u v) (moments u v)]
    dsimp only [F, G, reservedClassSevenRankPayoffV2]
    ring
  rw [hClass, hOuter, mul_add]
  rfl

end SKUpper
