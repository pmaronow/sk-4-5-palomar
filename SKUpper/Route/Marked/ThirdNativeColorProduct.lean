module
public import SKUpper.Route.ZeroProbeScalarTerminals
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.ScalarOnly SKUpper.RestOnly SKUpper.SplitRawTreeTest.separated
  SKUpper.SplitRawTreeTest.joined SKUpper.InactiveProbe.splitValues_of_normalization
  from SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main

def colorMoment (D : Trial) {k : ℕ} (G : OriginalTree k) (f : (Fin k → Bool) → ℝ) : ℝ :=
  ∫ z, f (SKUpper.Route.namedTerminalBits G (0 : Fin 1) z)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

theorem zeroColors_product {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k)
    (f g : (Fin k → Bool) → ℝ) :
    originalTestValue D (sourceFace 0 0) H.original (fun σ =>
      f (fun i => σ i (probeSite D 0)) * g (fun i => σ i (probeSite D 1))) =
      colorMoment D H.original f * colorMoment D H.original g := by
  let F : SourceTest D k := fun σ => f (fun i => σ i (probeSite D 0))
  let G : SourceTest D k := fun σ => g (fun i => σ i (probeSite D 1))
  let X : SplitRawTreeTest D := ⟨k,H,F,G⟩
  have hF : SKUpper.ScalarOnly F := fun σ τ h => congrArg f (funext h)
  have hne : probeSite D 1 ≠ probeSite D 0 := by
    intro e
    have he := congrArg Fin.val e
    simp [probeSite] at he
  have hG : SKUpper.RestOnly G := fun σ τ h => congrArg g (funext fun i => h i _ hne)
  have split := SKUpper.InactiveProbe.splitValues_of_normalization Marked.rawNormalizationV4
    D K tag dom 0 (by constructor <;> norm_num) X ⟨hF,hG⟩
  change originalTestValue D (sourceFace 0 0) H.original (fun σ => F σ * G σ) =
    originalTestValue D (sourceFace 0 0) H.original F * originalTestValue D (sourceFace 0 0) H.original G at split
  exact split.trans (congrArg₂ (· * ·) (SKUpper.Route.zeroProbe_namedTest dom H.original 0 f)
    (SKUpper.Route.zeroProbe_namedTest dom H.original 1 g))

end SKUpper.Route.MarkedHeat.ThirdNative
