module
public import SKUpper.Route.Marked.ClockOnlyAtomPrice
public import SKUpper.Route.Marked.ClockOnlyRootPrice
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked SKUpper.Marked.FiveScore ClockRetained
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

theorem normalizedClockOnlyAtom_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (A : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (j : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let X : RawTreeTest D := ⟨k,H,sourceSpinAtomV4 D σ⟩
    HasDerivAt (clock.profile D ζ color X j) (roundedClockScoreV5 ζ color X A j x) x := by
  intro X
  let M := sourceMesh H.original
  let R := fun t => M.row (compensatingOnlyRow D ζ color t) j
  let Z := fun t => rootNormalizer (R t)
  let m := fun t => rowTestValue D (R t) H.original X.test
  let E := roundedTrialV5 D M j
  let n := nativeFiveSum E (gridSource D H j) (clockGraftValue D (R x) X.test color)
  let r := roundedClockIndependentPair D H j (R x) color
  let a := incidentVariance D / 2
  have hr t : AdmissibleRow (R t) := admissible_rounded _ (clock.admissible D K tag dom ζ color t) M j
  have hz t : Z t ≠ 0 := (rootNormalizer_pos _ (rootTilt _ _ (hr t))).ne'
  have hnum : HasDerivAt (fun t => Z t * m t) (-(Z x * (a * (D.s * m x + n)))) x :=
    roundedClockOnlyAtom_hasDerivAt D K tag dom H hk ζ color σ j hx
  have hden : HasDerivAt Z (Z x * (D.s * (-a * (1-r)))) x :=
    roundedClockOnlyRoot_hasDerivAt_independentPair D K tag dom H ζ color j hx
  have h := hnum.div hden (hz x)
  have hm : (fun t => Z t * m t / Z t) = m := funext fun t => mul_div_cancel_left₀ _ (hz t)
  have hprofile : clock.profile D ζ color X j = m := by
    funext t
    change rowTestValue D (R t) ((sourceMesh H.original).tree H.original j) X.test = _
    rw [sourceMesh_tree_eq H.original j]
  rw [hprofile,roundedClockScore_eq_nativeFive_add_independent D ζ color X hk A hA j x (hr x)]
  change HasDerivAt m (-a * (n + D.s * (m x * r))) x
  change HasDerivAt (fun t => Z t * m t / Z t)
    ((-(Z x * (a * (D.s * m x + n))) * Z x - Z x * m x * (Z x * (D.s * (-a * (1-r))))) / (Z x)^2) x at h
  rw [hm] at h
  apply h.congr_deriv
  field_simp [hz x]
  ring

end SKUpper.Route.MarkedHeat
