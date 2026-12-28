module
public import SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper
open SKUpper.W.K_III_2_2_cubic_split_88eee01748b0
open scoped BigOperators

namespace SKUpper.Route

def protectedProbePair (D : Trial) : SourceTest D 4 := fun σ =>
  sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

def protectedCarriers (D : Trial) (q : Level) : SourceTest D 4 := fun σ =>
  rawProtectedTest D q false (σ 2) (σ 3)

def protectedProbeMean (D : Trial) (H : HistoryTree 4) : ℝ :=
  originalTestValue D (sourceFace 0 0) H.original (protectedProbePair D)

def protectedCarrierMean (D : Trial) (H : HistoryTree 4) (q : Level) : ℝ :=
  originalTestValue D (sourceFace 0 0) H.original (protectedCarriers D q)

def protectedCenteredProbe (D : Trial) (H : HistoryTree 4) : RawTreeTest D :=
  ⟨4, H, fun σ => protectedProbePair D σ - protectedProbeMean D H⟩

def protectedCenteredCarriers (D : Trial) (H : HistoryTree 4) (q : Level) : RawTreeTest D :=
  ⟨4, H, fun σ => protectedCarriers D q σ - protectedCarrierMean D H q⟩

def protectedCenteredJoint (D : Trial) (H : HistoryTree 4) (q : Level) : RawTreeTest D :=
  ⟨4, H, fun σ => (protectedCenteredProbe D H).test σ * (protectedCenteredCarriers D H q).test σ⟩

private theorem restOverlap_dependsOn_rest {D : Trial} {k : ℕ} (a b : Fin k) :
    DependsOn (Fin.castAdd 2) (fun σ : Fin k → SourceSpin D =>
      sourceRestOverlap D (σ a) (σ b)) := by
  intro σ τ h
  exact congrArg₂ (overlap (D.N - 1)) (funext (h a)) (funext (h b))

private theorem protectedRawCarrier_dependsOn_rest {D : Trial} {k : ℕ}
    (q : Level) (a b : Fin k) :
    DependsOn (Fin.castAdd 2) (fun σ : Fin k → SourceSpin D =>
      rawProtectedTest D q false (σ a) (σ b)) := by
  intro σ τ h
  simp only [rawProtectedTest, Bool.false_eq_true, ite_false, restOverlap_dependsOn_rest a b σ τ h]

private theorem appendRest_dependsOn_rest {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) : DependsOn (Fin.castAdd 2) (appendRestMoment (D := D) X false) := by
  intro σ τ h
  simp only [appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false, sourceDefect,
    restOverlap_dependsOn_rest X.first.1 X.first.2 σ τ h,
    restOverlap_dependsOn_rest X.second.1 X.second.2 σ τ h]

private theorem protected_prune_test {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    (U : AddressedAppend H) (P : SourceTest D k) :
    originalTestValue D (sourceFace 0 0) U.after.original (fun σ => P (σ ∘ U.keep.spin)) =
      originalTestValue D (sourceFace 0 0) H.original P := by
  have h := Marked.compensatedSourcePrunedRecordV3
  exact Marked.addressed_original_marginal h.2.1 h.2.2.2.1 hk U _
    (admissibleSource domain _) P

private theorem protected_prune_twice {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) (P : SourceTest D 4) :
    let X := A.summand u v
    originalTestValue D (sourceFace 0 0) X.history.original (fun σ => P (σ ∘ X.original)) =
      originalTestValue D (sourceFace 0 0) A.base.original P := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  change originalTestValue D (sourceFace 0 0) V.after.original
    (fun σ => P ((σ ∘ V.keep.spin) ∘ U.keep.spin)) = _
  rw [protected_prune_test domain (Nat.zero_lt_of_lt U.first.isLt) V (fun σ => P (σ ∘ U.keep.spin)),
    protected_prune_test domain (by decide) U P]

private def protectedPairAt (D : Trial) {H : HistoryTree 4} (X : ConnectedSummand H)
    (color : Fin 2) (i : Fin 3) : SourceTest D X.arity := fun σ =>
  let ab := X.pair 0 1 i
  sourceProbeFeature D color (σ ab.1) * sourceProbeFeature D color (σ ab.2)

private theorem probe_one_ne_zero (D : Trial) : probeSite D 1 ≠ probeSite D 0 := by
  intro h
  have hv := congrArg Fin.val h
  change D.N - 1 + 1 = D.N - 1 + 0 at hv
  omega

def protectedOrderedWithin (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) (c d : Fin 2) : ℝ :=
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let Y := (protectedCenteredJoint D A.base q).insert U (sourcePairTest D c (sourceDefect D))
  let Z := Y.insert V (sourcePairTest D d (sourceDefect D))
  Z.value (sourceFace 0 0)

private theorem protectedOrderedWithin_eq_test {D : Trial} (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) (c d : Fin 2) :
    let X := A.summand u v
    let e := protectedPairAt D X
    let G : SourceTest D X.arity := fun σ =>
      rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
    protectedOrderedWithin D q A u v c d =
      originalTestValue D (sourceFace 0 0) X.history.original (fun σ =>
        ((e 0 0 σ - protectedProbeMean D A.base) * e c 1 σ * e d 2 σ) *
        ((G σ - protectedCarrierMean D A.base q) * appendRestMoment X false σ)) := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  dsimp only [protectedOrderedWithin, RawTreeTest.value, RawTreeTest.insert, ConnectedAppends.summand]
  apply congrArg (originalTestValue D (sourceFace 0 0) V.after.original)
  funext σ
  have hmeet := pairMeet_keep V U.first U.second
  simp only [insertedTest, protectedCenteredJoint, protectedCenteredProbe, protectedCenteredCarriers,
    protectedProbePair, protectedCarriers, sourcePairTest, protectedPairAt, ConnectedSummand.pair,
    appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false, Function.comp_apply]
  change (_ * (_ * _ * sourceDefect D (pairMeet U.after.original (U.first, U.second)) _ _)) * _ =
    _ * (_ * (sourceDefect D (pairMeet V.after.original (V.keep.spin U.first, V.keep.spin U.second))
      _ _ * _))
  rw [hmeet]
  ring

theorem protectedOrderedWithin_polarized {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    protectedOrderedWithin D q A u v 0 0 - protectedOrderedWithin D q A u v 0 1 -
      protectedOrderedWithin D q A u v 1 0 =
    scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
      (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X false) 0 := by
  let X := A.summand u v
  let E := originalTestValue D (sourceFace 0 0) X.history.original
  let e := protectedPairAt D X
  let R := appendRestMoment (D := D) X false
  let G : SourceTest D X.arity := fun σ =>
    rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
  let m := E (e 0 0)
  let n := E G
  let B : SourceTest D X.arity := fun σ => (G σ - n) * R σ
  let P := fun (c d : Fin 2) (σ : Fin X.arity → SourceSpin D) =>
    (e 0 0 σ - m) * e c 1 σ * e d 2 σ
  let M := scalarPairMoment D X 0 1
  have hm : m = protectedProbeMean D A.base :=
    protected_prune_twice domain A u v (protectedProbePair D)
  have hn : n = protectedCarrierMean D A.base q :=
    protected_prune_twice domain A u v (protectedCarriers D q)
  have covariance : E B = restCovarianceAt X.history G R 0 :=
    centered_source_test domain X.history.original _ G R n
  have row (c d : Fin 2) : protectedOrderedWithin D q A u v c d = E (P c d) * E B := by
    rw [protectedOrderedWithin_eq_test q A u v c d, ← hm, ← hn]
    change E (fun σ => P c d σ * B σ) = E (P c d) * E B
    apply originalTestValue_mul_corner normalizedSource domain X.history.original
    · intro σ τ h
      simp only [P, e, protectedPairAt, sourceProbeFeature,
        show ∀ color, probeSite D color = Fin.natAdd (D.N - 1) color from fun _ => rfl, h]
    · intro σ τ h
      simp only [B, protectedRawCarrier_dependsOn_rest q (X.original 2) (X.original 3) σ τ h,
        appendRest_dependsOn_rest X σ τ h, G, R]
  have e0 (j : Fin 3) (σ τ : Fin X.arity → SourceSpin D)
      (h : ∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) : e 0 j σ = e 0 j τ := by
    simp only [e, protectedPairAt, sourceProbeFeature, h]
  have e1 (j : Fin 3) (σ τ : Fin X.arity → SourceSpin D)
      (h : ∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) : e 1 j σ = e 1 j τ := by
    simp only [e, protectedPairAt, sourceProbeFeature, fun a => h a _ (probe_one_ne_zero D)]
  have mixed (i j : Fin 3) : E (fun σ => ((e 0 0 σ - m) * e 0 i σ) * e 1 j σ) =
      (E (fun σ => e 0 0 σ * e 0 i σ) - m * E (e 0 i)) * E (e 1 j) := by
    calc
      _ = E (fun σ => (e 0 0 σ - m) * e 0 i σ) * E (e 1 j) :=
        isolated_color_zero_mul domain X.history (fun σ => (e 0 0 σ - m) * e 0 i σ) (e 1 j)
          (fun σ τ h => by rw [e0 0 σ τ h, e0 i σ τ h]) (e1 j)
      _ = _ := congrArg (· * E (e 1 j))
        (centered_source_test domain X.history.original _ (e 0 0) (e 0 i) m)
  have h00 : E (P 0 0) = E (fun σ => e 0 0 σ * e 0 1 σ * e 0 2 σ) -
      m * E (fun σ => e 0 1 σ * e 0 2 σ) := by
    simpa only [P, mul_assoc] using
      centered_source_test domain X.history.original _ (e 0 0) (fun σ => e 0 1 σ * e 0 2 σ) m
  have h01 : E (P 0 1) = (E (fun σ => e 0 0 σ * e 0 1 σ) - m * E (e 0 1)) * E (e 1 2) :=
    mixed 1 2
  have h10 : E (P 1 0) = (E (fun σ => e 0 0 σ * e 0 2 σ) - m * E (e 0 2)) * E (e 1 1) :=
    (congrArg E (funext fun σ => mul_right_comm (e 0 0 σ - m) (e 1 1 σ) (e 0 2 σ))).trans
      (mixed 2 1)
  have block (c : Fin 2) (S : Finset (Fin 3)) : E (fun σ => ∏ j ∈ S, e c j σ) = M S :=
    zeroProbePairBlock_eq_response domain X.history.original c (X.pair 0 1) S
  have single (c : Fin 2) (j : Fin 3) : E (e c j) = M {j} := by
    simpa only [Finset.prod_singleton] using block c {j}
  have pair (i j : Fin 3) (h : i ≠ j) : E (fun σ => e 0 i σ * e 0 j σ) = M {i, j} := by
    have hi : i ∉ ({j} : Finset (Fin 3)) := by simpa only [Finset.mem_singleton] using h
    simpa only [Finset.prod_insert hi, Finset.prod_singleton] using block 0 {i, j}
  have triple : E (fun σ => e 0 0 σ * e 0 1 σ * e 0 2 σ) = M {0, 1, 2} := by
    simpa only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton, mul_assoc] using block 0 {0, 1, 2}
  change _ = scalarSourceCumulant D X 0 1 * restCovarianceAt X.history G R 0
  rw [row 0 0, row 0 1, row 1 0, h00, h01, h10, covariance, triple,
    pair 1 2 (by decide), pair 0 1 (by decide), pair 0 2 (by decide),
    show m = M {0} from single 0 0, single 0 1, single 0 2, single 1 1, single 1 2,
    scalarSourceCumulant_centeredV3]
  simp only [← sub_mul]
  rfl

def protectedResponseQuadraticReadout {D : Trial} {I : Type} (q : I → Level)
    (A : I → ConnectedAppends D 4) : ScheduledMoveRows.Readout (.ofConnected A) := fun x u v =>
  let X := (A x).summand u v
  scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
    (fun σ => rawProtectedTest D (q x) false (σ (X.original 2)) (σ (X.original 3)))
    (appendRestMoment X false) 0

set_option maxHeartbeats 400000 in
theorem integral_protectedPolarizedWithin {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I] (q : I → Level)
    {A : I → ConnectedAppends D 4} {R : ScheduledMoveRows D (.ofConnected A)}
    (support : R.Supports (protectedResponseQuadraticReadout q A))
    (π : MeasureTheory.Measure I) [MeasureTheory.IsFiniteMeasure π] {g : I → ℝ}
    (hg : Measurable g) (bound : ℝ) (hbound : ∀ x, |g x| ≤ bound) :
    (∫ x, g x * (A x).integral (fun u v =>
      protectedOrderedWithin D (q x) (A x) u v 0 0 -
      protectedOrderedWithin D (q x) (A x) u v 0 1 -
      protectedOrderedWithin D (q x) (A x) u v 1 0) ∂π) =
      ∑ i, ∫ z, g z.1.1 * R.density (protectedResponseQuadraticReadout q A) i z
      ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
        (rankPairLaw D (R.cell i).secondUsage)) := by
  have h : (fun x u v => protectedOrderedWithin D (q x) (A x) u v 0 0 -
      protectedOrderedWithin D (q x) (A x) u v 0 1 -
      protectedOrderedWithin D (q x) (A x) u v 1 0) = protectedResponseQuadraticReadout q A := by
    funext x u v
    exact protectedOrderedWithin_polarized domain (q x) (A x) u v
  exact (congrArg (fun f : ScheduledMoveRows.Readout (.ofConnected A) =>
    ∫ x, g x * (A x).integral (f x) ∂π) h).trans
    (support.weighted_integral_connected π hg bound hbound)

end SKUpper.Route
