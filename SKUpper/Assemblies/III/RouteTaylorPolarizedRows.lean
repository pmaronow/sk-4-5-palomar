module
public import SKUpper.Assemblies.III.RouteTaylorZeroScalarContact
public import SKUpper.Assemblies.III.ActiveRowConnectedCornerV3
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.Assemblies.Infrastructure.ConcreteClockAdmissibility

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open FiniteTerminalGenealogy
open scoped BigOperators

namespace SKUpper.Route

private theorem normalizedSource : RawNormalizationStatement :=
  (Marked.physicalNormalizationV3 Marked.trialVarianceTransportV4).2

private theorem admissibleSource {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) : AdmissibleRow (twoProbeRow D ζ) :=
  (concreteClockAdmissibility_of_varianceMapTransport Marked.trialVarianceTransportV4
    D K tag domain.2.1 domain.2.2).1 ζ

def probePairAt (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H) (color : Fin 2)
    (j : Fin 3) : SourceTest D X.arity := fun σ =>
  let ab := X.pair 0 1 j
  sourceProbeFeature D color (σ ab.1) * sourceProbeFeature D color (σ ab.2)

def oneOriginalCenteredProbe (D : Trial) (H : HistoryTree 2) : RawTreeTest D :=
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  ⟨2, H, fun σ => P σ - originalTestValue D (sourceFace 0 0) H.original P⟩

def oneOriginalOrderedWithin (D : Trial) (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) (first second : Fin 2) : ℝ :=
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let Y := (oneOriginalCenteredProbe D A.base).insert U (sourcePairTest D first (sourceDefect D))
  let Z := Y.insert V (sourcePairTest D second (sourceDefect D))
  Z.value (sourceFace 0 0)

private theorem source_test_integrable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k)
    (ζ : SourceParameters) (P : SourceTest D k) :
    Integrable (fun z : (Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree) => P (fun i =>
      spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D) (G.labels i) z.2))
      (rawLaw (twoProbeRow D ζ) G.level G.tree) := by
  have := (normalizedSource D K tag domain.2.1 domain.2.2 ζ).2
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

private theorem centered_source_test {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (ζ : SourceParameters)
    (P Q : SourceTest D k) (m : ℝ) :
    originalTestValue D ζ G (fun σ => (P σ - m) * Q σ) =
    originalTestValue D ζ G (fun σ => P σ * Q σ) - m * originalTestValue D ζ G Q := by
  have hp := source_test_integrable domain G ζ (fun σ => P σ * Q σ)
  have hq := source_test_integrable domain G ζ Q
  unfold originalTestValue
  simp_rw [sub_mul]
  rw [integral_sub hp (hq.const_mul m), integral_const_mul]

private theorem isolated_color_zero_mul {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (P Q : SourceTest D k)
    (hP : ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) → P σ = P τ)
    (hQ : ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → Q σ = Q τ) :
    originalTestValue D (sourceFace 0 0) H.original (fun σ => P σ * Q σ) =
    originalTestValue D (sourceFace 0 0) H.original P *
      originalTestValue D (sourceFace 0 0) H.original Q :=
  InactiveProbe.splitValues_of_normalization normalizedSource D K tag domain 0
    ⟨le_rfl, zero_le_one⟩ ⟨k, H, P, Q⟩ ⟨hP, hQ⟩

private theorem old_probe_value {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (A : ConnectedAppends D 2)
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
    Marked.addressed_original_marginal h.2.1 h.2.2.2.1 hk B ζ (admissibleSource domain ζ) Q
  change originalTestValue D ζ V.after.original (fun σ => P ((σ ∘ V.keep.spin) ∘ U.keep.spin)) =
    originalTestValue D ζ A.base.original P
  rw [pruned (Nat.zero_lt_of_lt U.first.isLt) V (fun σ => P (σ ∘ U.keep.spin)), pruned (by decide) U P]

private theorem orderedWithin_value {D : Trial} (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) (c d : Fin 2) :
    let X := A.summand u v
    let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    let m := originalTestValue D (sourceFace 0 0) A.base.original P
    oneOriginalOrderedWithin D A u v c d =
      originalTestValue D (sourceFace 0 0) X.history.original (fun σ =>
        ((probePairAt D X 0 0 σ - m) * probePairAt D X c 1 σ * probePairAt D X d 2 σ) *
          appendRestMoment X false σ) := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  dsimp only [oneOriginalOrderedWithin, RawTreeTest.value, RawTreeTest.insert, ConnectedAppends.summand]
  apply congrArg (originalTestValue D (sourceFace 0 0) V.after.original)
  funext σ
  have hmeet := pairMeet_keep V U.first U.second
  simp only [insertedTest, oneOriginalCenteredProbe, sourcePairTest,
    probePairAt, ConnectedSummand.pair, appendRestMoment,
    restoredDefect, Bool.false_eq_true, ite_false, Function.comp_apply]
  change (_ * (_ * _ * sourceDefect D (pairMeet U.after.original (U.first, U.second)) _ _)) * _ =
    _ * (sourceDefect D (pairMeet V.after.original (V.keep.spin U.first, V.keep.spin U.second)) _ _ * _)
  rw [hmeet]
  ring

theorem oneOriginalOrderedWithin_polarized {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (A : ConnectedAppends D 2)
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
  have hRest : W.K_III_2_2_cubic_split_88eee01748b0.DependsOn
      (Fin.castAdd 2 : Fin (D.N - 1) → _) R := by
    intro σ τ h
    have hh (ab : Fin X.arity × Fin X.arity) :
        sourceRestOverlap D (σ ab.1) (σ ab.2) = sourceRestOverlap D (τ ab.1) (τ ab.2) :=
      congrArg₂ (overlap (D.N - 1)) (funext (h ab.1)) (funext (h ab.2))
    simp only [R, appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false, sourceDefect, hh]
  let P := fun (c d : Fin 2) (σ : Fin X.arity → SourceSpin D) => (e 0 0 σ - m) * e c 1 σ * e d 2 σ
  have factor (c d : Fin 2) : E (fun σ => P c d σ * R σ) = E (P c d) * E R := by
    apply W.K_III_2_2_cubic_split_88eee01748b0.originalTestValue_mul_corner
      normalizedSource domain H.original _ _ _ hRest
    intro σ τ h
    simp only [P, e, probePairAt, sourceProbeFeature,
      show ∀ color, probeSite D color = Fin.natAdd (D.N - 1) color from fun _ => rfl, h]
  have pr (c d : Fin 2) : oneOriginalOrderedWithin D A u v c d = E (P c d) * E R := by
    rw [orderedWithin_value A u v c d, ← old_probe_value domain A u v]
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
        isolated_color_zero_mul domain H (fun σ => (e 0 0 σ - m) * e 0 i σ) (e 1 j)
          (fun σ τ h => by rw [he0 0 σ τ h, he0 i σ τ h]) (he1 j)
      _ = _ := congrArg (fun x => x * E (e 1 j))
        (centered_source_test domain H.original ζ (e 0 0) (e 0 i) m)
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
      centered_source_test domain H.original ζ (e 0 0) (fun σ => e 0 1 σ * e 0 2 σ) m
  have block (color : Fin 2) (B : Finset (Fin 3)) :
      E (fun σ => ∏ b ∈ B, e color b σ) = M B :=
    zeroProbePairBlock_eq_response domain H.original color (X.pair 0 1) B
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

def oneOriginalPolarizedWithinReadout {D : Trial} {I : Type} (A : I → ConnectedAppends D 2) :
    ScheduledMoveRows.Readout (.ofConnected A) := fun x u v =>
  oneOriginalOrderedWithin D (A x) u v 0 0 - oneOriginalOrderedWithin D (A x) u v 0 1 -
    oneOriginalOrderedWithin D (A x) u v 1 0

theorem oneOriginalPolarizedWithinReadout_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {I : Type} (A : I → ConnectedAppends D 2) :
    oneOriginalPolarizedWithinReadout A = oneOriginalResponseQuadraticReadout A := by
  funext x u v
  exact oneOriginalOrderedWithin_polarized domain (A x) u v

theorem integral_oneOriginalPolarizedWithin {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I]
    {A : I → ConnectedAppends D 2} {R : ScheduledMoveRows D (.ofConnected A)}
    (support : R.Supports (oneOriginalResponseQuadraticReadout A))
    (π : Measure I) [IsFiniteMeasure π] {g : I → ℝ} (hg : Measurable g)
    (bound : ℝ) (hbound : ∀ x, |g x| ≤ bound) :
    (∫ x, g x * (A x).integral (oneOriginalPolarizedWithinReadout A x) ∂π) =
      ∑ i, ∫ z, g z.1.1 * R.density (oneOriginalResponseQuadraticReadout A) i z
      ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
        (rankPairLaw D (R.cell i).secondUsage)) := by
  rw [oneOriginalPolarizedWithinReadout_eq domain A]
  exact support.weighted_integral_connected π hg bound hbound

end SKUpper.Route
