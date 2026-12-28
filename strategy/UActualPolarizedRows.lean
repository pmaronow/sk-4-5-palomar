module
public import UActualZeroProbe
public import UActualSplit
public import SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper SKUpper SKUpper.Marked
open FiniteTerminalGenealogy SKUpper.Route
open scoped BigOperators

namespace SKSharp
noncomputable section

open private orderedWithin_value from SKUpper.Assemblies.III.RouteTaylorPolarizedRows

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem actualSourceTest_integrable {D : Trial}
    (clock : VarianceClockGeometry D) {k : ℕ} (G : OriginalTree k)
    (ζ : SourceParameters) (P : SourceTest D k) :
    Integrable (fun z : (Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree) => P (fun i =>
      spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D) (G.labels i) z.2))
      (rawLaw (twoProbeRow D ζ) G.level G.tree) := by
  have := (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let read := fun (z : (Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree)) (i : Fin k) =>
    spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D) (G.labels i) z.2
  have hm : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  refine Integrable.of_bound ((measurable_of_finite P).comp hm).aestronglyMeasurable
    (∑ σ : Fin k → SourceSpin D, |P σ|) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun σ _ => abs_nonneg (P σ)) (Finset.mem_univ (read z))

theorem actualCenteredSourceTest {D : Trial}
    (clock : VarianceClockGeometry D) {k : ℕ} (G : OriginalTree k) (ζ : SourceParameters)
    (P Q : SourceTest D k) (m : ℝ) :
    originalTestValue D ζ G (fun σ => (P σ - m) * Q σ) =
    originalTestValue D ζ G (fun σ => P σ * Q σ) - m * originalTestValue D ζ G Q := by
  have hp := actualSourceTest_integrable clock G ζ (fun σ => P σ * Q σ)
  have hq := actualSourceTest_integrable clock G ζ Q
  unfold originalTestValue
  simp_rw [sub_mul]
  rw [integral_sub hp (hq.const_mul m), integral_const_mul]

theorem actualIsolatedColorZeroMul {D : Trial}
    (clock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (P Q : SourceTest D k)
    (hP : ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) → P σ = P τ)
    (hQ : ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → Q σ = Q τ) :
    originalTestValue D (sourceFace 0 0) H.original (fun σ => P σ * Q σ) =
    originalTestValue D (sourceFace 0 0) H.original P *
      originalTestValue D (sourceFace 0 0) H.original Q :=
  actualOriginalProduct_zero_color clock H P Q hP hQ

private theorem actualOldProbeValue {D : Trial}
    (clock : VarianceClockGeometry D) (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    originalTestValue D (sourceFace 0 0) X.history.original (probePairAt D X 0 0) =
      originalTestValue D (sourceFace 0 0) A.base.original P := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let ζ := sourceFace 0 0
  have h := Marked.compensatedSourcePrunedRecordV3
  have pruned {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (B : AddressedAppend H) (Q : SourceTest D k) :
      originalTestValue D ζ B.after.original (fun σ => Q (σ ∘ B.keep.spin)) =
        originalTestValue D ζ H.original Q :=
    Marked.addressed_original_marginal h.2.1 h.2.2.2.1 hk B ζ ((rows_of_clockGeometry D clock).1 ζ) Q
  change originalTestValue D ζ V.after.original (fun σ => P ((σ ∘ V.keep.spin) ∘ U.keep.spin)) =
    originalTestValue D ζ A.base.original P
  rw [pruned (Nat.zero_lt_of_lt U.first.isLt) V (fun σ => P (σ ∘ U.keep.spin)), pruned (by decide) U P]

theorem actualOneOriginalOrderedWithinPolarized {D : Trial}
    (clock : VarianceClockGeometry D) (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    oneOriginalOrderedWithin D A u v 0 0 - oneOriginalOrderedWithin D A u v 0 1 -
      oneOriginalOrderedWithin D A u v 1 0 =
    scalarSourceCumulant D X 0 1 * oneOriginalZeroSourceRest D X := by
  let X := A.summand u v
  let H := X.history
  let ζ := sourceFace 0 0
  let E := originalTestValue D ζ H.original
  let e := probePairAt D X
  let R := appendRestMoment (D := D) X false
  let m := E (e 0 0)
  let M := scalarPairMoment D X 0 1
  have hRest : ∀ σ τ, (∀ i j : _, σ i (Fin.castAdd 2 (j : Fin (D.N-1))) =
      τ i (Fin.castAdd 2 j)) → R σ = R τ := by
    intro σ τ h
    have hh (ab : Fin X.arity × Fin X.arity) :
        sourceRestOverlap D (σ ab.1) (σ ab.2) = sourceRestOverlap D (τ ab.1) (τ ab.2) :=
      congrArg₂ (overlap (D.N - 1)) (funext (h ab.1)) (funext (h ab.2))
    simp only [R, appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false, sourceDefect, hh]
  let P := fun (c d : Fin 2) (σ : Fin X.arity → SourceSpin D) => (e 0 0 σ - m) * e c 1 σ * e d 2 σ
  have factor (c d : Fin 2) : E (fun σ => P c d σ * R σ) = E (P c d) * E R := by
    apply actualOriginalProduct_zero_probes clock H.original _ _ _ hRest
    intro σ τ h
    simp only [P, e, probePairAt, sourceProbeFeature,
      show ∀ color, probeSite D color = Fin.natAdd (D.N - 1) color from fun _ => rfl, h]
  have pr (c d : Fin 2) : oneOriginalOrderedWithin D A u v c d = E (P c d) * E R := by
    rw [orderedWithin_value A u v c d, ← actualOldProbeValue clock A u v]
    exact factor c d
  have he0 (j : Fin 3) (σ τ : Fin X.arity → SourceSpin D)
      (h : ∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) : e 0 j σ = e 0 j τ := by
    simp only [e, probePairAt, sourceProbeFeature, h]
  have he1 (j : Fin 3) (σ τ : Fin X.arity → SourceSpin D)
      (h : ∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) : e 1 j σ = e 1 j τ := by
    have hne : probeSite D 1 ≠ probeSite D 0 := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      change D.N - 1 + 1 = D.N - 1 + 0 at hVal
      omega
    simp only [e, probePairAt, sourceProbeFeature, fun a => h a _ hne]
  have mixed (i j : Fin 3) : E (fun σ => ((e 0 0 σ - m) * e 0 i σ) * e 1 j σ) =
      (E (fun σ => e 0 0 σ * e 0 i σ) - m * E (e 0 i)) * E (e 1 j) := by
    calc
      _ = E (fun σ => (e 0 0 σ - m) * e 0 i σ) * E (e 1 j) :=
        actualIsolatedColorZeroMul clock H (fun σ => (e 0 0 σ - m) * e 0 i σ) (e 1 j)
          (fun σ τ h => by rw [he0 0 σ τ h, he0 i σ τ h]) (he1 j)
      _ = _ := congrArg (fun x => x * E (e 1 j))
        (actualCenteredSourceTest clock H.original ζ (e 0 0) (e 0 i) m)
  have h01 : E (P 0 1) = (E (fun σ => e 0 0 σ * e 0 1 σ) - m * E (e 0 1)) * E (e 1 2) :=
    mixed 1 2
  have h10 : E (P 1 0) = (E (fun σ => e 0 0 σ * e 0 2 σ) - m * E (e 0 2)) * E (e 1 1) := by
    calc
      _ = E (fun σ => ((e 0 0 σ - m) * e 0 2 σ) * e 1 1 σ) :=
        congrArg E (funext fun σ => mul_right_comm _ _ _)
      _ = _ := mixed 2 1
  have h00 : E (P 0 0) = E (fun σ => e 0 0 σ * e 0 1 σ * e 0 2 σ) -
      m * E (fun σ => e 0 1 σ * e 0 2 σ) := by
    simpa only [P, mul_assoc] using
      actualCenteredSourceTest clock H.original ζ (e 0 0) (fun σ => e 0 1 σ * e 0 2 σ) m
  have block (color : Fin 2) (B : Finset (Fin 3)) :
      E (fun σ => ∏ b ∈ B, e color b σ) = M B :=
    actualZeroProbePairBlock_eq_response clock H.original color (X.pair 0 1) B
  have b₀ : m = M {0} := by simpa only [Finset.prod_singleton] using block 0 {0}
  have b₁ (c : Fin 2) : E (e c 1) = M {1} := by simpa only [Finset.prod_singleton] using block c {1}
  have b₂ (c : Fin 2) : E (e c 2) = M {2} := by simpa only [Finset.prod_singleton] using block c {2}
  have b₀₁ : E (fun σ => e 0 0 σ * e 0 1 σ) = M {0, 1} := by
    simpa only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.prod_singleton] using block 0 {0, 1}
  have b₀₂ : E (fun σ => e 0 0 σ * e 0 2 σ) = M {0, 2} := by
    simpa only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton] using block 0 {0, 2}
  have b₁₂ : E (fun σ => e 0 1 σ * e 0 2 σ) = M {1, 2} := by
    simpa only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton] using block 0 {1, 2}
  have b₀₁₂ : E (fun σ => e 0 0 σ * e 0 1 σ * e 0 2 σ) = M {0, 1, 2} := by
    simpa only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton, mul_assoc] using block 0 {0, 1, 2}
  change _ = scalarSourceCumulant D X 0 1 * E R
  rw [pr 0 0, pr 0 1, pr 1 0, h00, h01, h10, b₀₁₂, b₁₂, b₀₁, b₀₂, b₀, b₁ 0, b₁ 1, b₂ 0, b₂ 1]
  change _ = (M {0, 1, 2} - M {0} * M {1, 2} - M {1} * M {0, 2} -
    M {2} * M {0, 1} + 2 * M {0} * M {1} * M {2}) * E R
  ring

end
end SKSharp
