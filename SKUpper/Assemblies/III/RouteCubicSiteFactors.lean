module
public import SKUpper.Assemblies.III.RouteCubicSiteRankComparison
public import SKUpper.Route.SplitIndependentRankKernel
import all SKUpper.Assemblies.III.ActiveRowSiteTransfer
import all SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Route.SplitIndependentRankKernel
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.CubicSite

open private abs_clip_sub_clip testIntegrable abs_value_le from SKUpper.Assemblies.III.ActiveRowSiteTransfer
open private site_product_change sourceRestOverlap_site_change from
  SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
open private supported_mean from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private restoredDefect_abs_le from SKUpper.Route.SplitIndependentRankKernel

set_option backward.isDefEq.respectTransparency false

structure Factor (D : Trial) where
  arity : ℕ
  history : HistoryTree arity
  scalar : SourceTest D arity
  rest : SourceTest D arity
  full : SourceTest D arity

abbrev Factor.read {D : Trial} (full : Bool) (X : Factor D) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,X.scalar,match full with | false => X.rest | true => X.full⟩

def Factor.insert {D : Trial} (X : Factor D) (U : AddressedAppend X.history)
    (c : Fin 2) : Factor D :=
  ⟨U.arity,U.after,insertedTest U X.scalar (sourcePairTest D c (fun _ _ _ => 1)),
    insertedTest U X.rest (restoredDefect D false),insertedTest U X.full (restoredDefect D true)⟩

def independentFactor {D : Trial} (H : HistoryTree 2) (c : Fin 2) : Factor D :=
  let X := splitIndependentRawTest D H c false
  let Y := splitIndependentRawTest D H c true
  ⟨2,H,X.scalarTest,X.restTest,Y.restTest⟩

@[simp] theorem Factor.read_insert {D : Trial} (full : Bool) (X : Factor D)
    (U : AddressedAppend X.history) (c : Fin 2) :
    (X.insert U c).read full = (X.read full).insert U c full := by
  cases full <;> rfl

@[simp] theorem independentFactor_read {D : Trial} (full : Bool) (H : HistoryTree 2) (c : Fin 2) :
    (independentFactor H c).read full = splitIndependentRawTest D H c full := by
  cases full <;> rfl

def FactorBound {D : Trial} (B : ℝ) (X : Factor D) : Prop :=
  0 < X.arity ∧ (∀ σ, |X.scalar σ| ≤ B) ∧ (∀ σ, |X.rest σ| ≤ B) ∧
    (∀ σ, |X.full σ| ≤ B) ∧ ∀ σ, |X.rest σ - X.full σ| ≤ B / (D.N : ℝ)

theorem FactorBound.mono {D : Trial} {B B' : ℝ} {X : Factor D}
    (bound : FactorBound B X) (h : B ≤ B') : FactorBound B' X :=
  ⟨bound.1, fun σ => (bound.2.1 σ).trans h, fun σ => (bound.2.2.1 σ).trans h,
    fun σ => (bound.2.2.2.1 σ).trans h,
    fun σ => (bound.2.2.2.2 σ).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem abs_restoredDefect_sub {D : Trial} (hN : 2 ≤ D.N)
    (hterminal : (1 : Level) ∉ freeSupport D) {z : Level}
    (supported : z = 0 ∨ z ∈ freeSupport D) (σ τ : SourceSpin D) :
    |restoredDefect D false z σ τ - restoredDefect D true z σ τ| ≤ 2 / (D.N : ℝ) := by
  change |(sourceRestOverlap D σ τ - extendedMean D z) -
    (sourceFullOverlap D 1 σ τ - expectedSelfOverlap D z)| ≤ _
  rw [supported_mean D z supported hterminal, sub_sub_sub_cancel_right]
  exact sourceRestOverlap_site_change D hN σ τ

theorem abs_protectedTest_sub {D : Trial} (hN : 2 ≤ D.N) (q : Level) (σ τ : SourceSpin D) :
    |rawProtectedTest D q false σ τ - rawProtectedTest D q true σ τ| ≤ 2 / (D.N : ℝ) := by
  simp only [rawProtectedTest, Bool.false_eq_true, ite_false, ite_true, sub_sub_sub_cancel_right]
  exact (abs_clip_sub_clip _ _ _).trans (by
    rw [sub_sub_sub_cancel_right]
    exact sourceRestOverlap_site_change D hN σ τ)

theorem abs_protectedTest_le_two (D : Trial) (q : Level) (full : Bool) (σ τ : SourceSpin D) :
    |rawProtectedTest D q full σ τ| ≤ 2 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hwidth : endpointWidth D.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  exact (rawProtectedTest_abs_le D q full σ τ).trans (by linarith)

theorem FactorBound.insert {D : Trial} (hN : 2 ≤ D.N)
    (hterminal : (1 : Level) ∉ freeSupport D) {X : Factor D} (U : AddressedAppend X.history)
    {B : ℝ} (hB : 0 ≤ B) (bound : FactorBound B X) (c : Fin 2)
    (supported : pairMeet U.after.original (U.first,U.second) = 0 ∨
      pairMeet U.after.original (U.first,U.second) ∈ freeSupport D) :
    FactorBound (4 * B) (X.insert U c) := by
  let z := pairMeet U.after.original (U.first,U.second)
  refine ⟨Fin.pos U.first, ?_, ?_, ?_, ?_⟩
  · intro σ
    change |insertedTest U X.scalar (sourcePairTest D c (fun _ _ _ => 1)) σ| ≤ _
    simpa [insertedTest, sourcePairTest, sourceProbeFeature, abs_mul] using
      (bound.2.1 (σ ∘ U.keep.spin)).trans (by linarith : B ≤ 4 * B)
  · intro σ
    change |X.rest (σ ∘ U.keep.spin) * restoredDefect D false z (σ U.first) (σ U.second)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (bound.2.2.1 _) (restoredDefect_abs_le hN false z _ _) (abs_nonneg _) hB).trans (by linarith)
  · intro σ
    change |X.full (σ ∘ U.keep.spin) * restoredDefect D true z (σ U.first) (σ U.second)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (bound.2.2.2.1 _) (restoredDefect_abs_le hN true z _ _) (abs_nonneg _) hB).trans (by linarith)
  · intro σ
    change |X.rest (σ ∘ U.keep.spin) * restoredDefect D false z (σ U.first) (σ U.second) -
      X.full (σ ∘ U.keep.spin) * restoredDefect D true z (σ U.first) (σ U.second)| ≤ _
    exact (site_product_change (bound.2.2.1 _) (restoredDefect_abs_le hN true z _ _)
      (bound.2.2.2.2 _) (abs_restoredDefect_sub hN hterminal supported _ _)).trans_eq (by ring)

theorem independentFactor_bound {D : Trial} (hN : 2 ≤ D.N)
    (hterminal : (1 : Level) ∉ freeSupport D) (H : HistoryTree 2) (c : Fin 2)
    (supported : pairMeet H.original (0,1) = 0 ∨ pairMeet H.original (0,1) ∈ freeSupport D) :
    FactorBound 2 (independentFactor (D := D) H c) := by
  refine ⟨by change 0 < 2; decide, ?_, ?_, ?_, ?_⟩
  · intro σ
    simp [independentFactor,splitIndependentRawTest,rawIndependentTest,sourcePairTest,sourceProbeFeature,abs_mul]
  · intro σ
    exact restoredDefect_abs_le hN false (pairMeet H.original (0,1)) _ _
  · intro σ
    exact restoredDefect_abs_le hN true (pairMeet H.original (0,1)) _ _
  · intro σ
    exact abs_restoredDefect_sub hN hterminal supported _ _

theorem FactorBound.read_value {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {B : ℝ} {X : Factor D} (bound : FactorBound B X) :
    (∀ full, |(X.read full).value 1| ≤ B * B) ∧
    |(X.read false).value 1 - (X.read true).value 1| ≤ B * B / (D.N : ℝ) := by
  let G := X.history.original
  let E (ζ : SourceParameters) := originalTestValue D ζ G
  have prob (ζ) := (Marked.rawNormalizationV4 D K tag dom.2.1 dom.2.2 ζ).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hB : 0 ≤ B := (abs_nonneg _).trans (bound.2.1 (fun _ _ => false))
  have hS : |E (sourceFace 0 0) X.scalar| ≤ B :=
    abs_value_le G _ _ (prob _) B bound.2.1
  have hR (P : SourceTest D X.arity) (hp : ∀ σ, |P σ| ≤ B) : |E (sourceFace 0 1) P| ≤ B :=
    abs_value_le G _ P (prob _) B hp
  have hsub : E (sourceFace 0 1) (fun σ => X.rest σ - X.full σ) =
      E (sourceFace 0 1) X.rest - E (sourceFace 0 1) X.full :=
    integral_sub (testIntegrable G _ X.rest (prob _)) (testIntegrable G _ X.full (prob _))
  refine ⟨fun full => ?_, ?_⟩
  · cases full
    · change |E (sourceFace 0 0) X.scalar * E (sourceFace 0 1) X.rest| ≤ _
      rw [abs_mul]
      exact mul_le_mul hS (hR _ bound.2.2.1) (abs_nonneg _) hB
    · change |E (sourceFace 0 0) X.scalar * E (sourceFace 0 1) X.full| ≤ _
      rw [abs_mul]
      exact mul_le_mul hS (hR _ bound.2.2.2.1) (abs_nonneg _) hB
  · change |E (sourceFace 0 0) X.scalar * E (sourceFace 0 1) X.rest -
      E (sourceFace 0 0) X.scalar * E (sourceFace 0 1) X.full| ≤ _
    rw [← mul_sub, ← hsub, abs_mul]
    exact (mul_le_mul hS (abs_value_le G _ _ (prob _) _ bound.2.2.2.2) (abs_nonneg _) hB).trans_eq (by ring)

end SKUpper.Route.CubicSite
