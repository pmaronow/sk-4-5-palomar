module
public import SKUpper.Route.Marked.RoundedClockNativeFive
public import SKUpper.Route.Marked.FiniteClockNativeContacts
import all SKUpper.Route.Marked.HeatBasis
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.ClockRetainedScoresV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.ClockRetained SKUpper.Marked.IncidentSpatial
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat

open private integral_atoms from SKUpper.Route.Marked.HeatBasis
open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private rounded_admissible from SKUpper.MarkedAdapters.ClockRetainedScoresV5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem spinAtomExpansion (D : Trial) {k : ℕ} (P : SourceTest D k)
    (s : Fin k → SourceSpin D) : P s = ∑ σ, P σ * sourceSpinAtomV4 D σ s := by
  simp [sourceSpinAtomV4,mul_ite]

private theorem clockRowTest_eq_sum_atoms (D : Trial) {k : ℕ} (G : OriginalTree k)
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (P : SourceTest D k) :
    rowTestValue D R G P = ∑ σ, P σ * rowTestValue D R G (sourceSpinAtomV4 D σ) := by
  let μ := rawLaw R G.level G.tree
  let _ : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2
    _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let read (z : RawSample ((D.N-1)+2) G.tree) (i : Fin k) :=
    spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) z.2
  have hm : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  unfold rowTestValue
  apply integral_atoms μ P (fun z => P (read z)) (fun σ z => sourceSpinAtomV4 D σ (read z))
  · intro σ
    have hAtom : Measurable (sourceSpinAtomV4 D σ) := Measurable.of_discrete
    exact (integrable_const (1 : ℝ)).mono' (hAtom.comp hm).aestronglyMeasurable
      (.of_forall fun z => by by_cases h : read z = σ <;> simp [sourceSpinAtomV4,h])
  · intro z
    exact spinAtomExpansion D P (read z)

theorem roundedClockScore_eq_sum_atoms (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) (ζ : SourceParameters)
    (color : Fin 2) (j : ℕ) (x : ℝ)
    (hR : AdmissibleRow ((sourceMesh H.original).row (clock.row D ζ color x) j)) (P : SourceTest D k) :
    roundedClockScoreV5 ζ color ⟨k,H,P⟩ A j x =
      ∑ σ, P σ * roundedClockScoreV5 ζ color ⟨k,H,sourceSpinAtomV4 D σ⟩ A j x := by
  let M := sourceMesh H.original
  let R := M.row (clock.row D ζ color x) j
  let E := roundedTrialV5 D M j
  let B := gridSource D H j
  let atom := sourceSpinAtomV4 D (k := k)
  let score (Q : SourceTest D k) := roundedClockScoreV5 ζ color ⟨k,H,Q⟩ A j x
  let N (Q : SourceTest D k) := nativeFiveSum E B (clockGraftValue D R Q color)
  let receive := rowTestValue D R H.original
  let pair := roundedClockIndependentPair D H j R color
  let c := -(incidentVariance D / 2)
  have hScore (Q : SourceTest D k) : score Q = c * (N Q + D.s * (receive Q * pair)) :=
    roundedClockScore_eq_nativeFive_add_independent D ζ color ⟨k,H,Q⟩ hk A hA j x hR
  have hContacts (Q : SourceTest D k) :=
    clockNativeContactIntegral_eq_nativeFive D H hk j R hR Q color B (gridSource_geometry D H j)
  have hN : N P = ∑ σ, P σ * N (atom σ) := by
    have eq (Q : SourceTest D k) : N Q = clockNativeContactIntegral D E R H Q color :=
      (hContacts Q).2.symm
    simp_rw [eq]
    unfold clockNativeContactIntegral
    let μ := rawLaw R H.original.level H.original.tree
    let read (z : RowRecord ((D.N-1)+2) k H) (i : Fin k) :=
      spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2
    let pay (z : RowRecord ((D.N-1)+2) k H) :=
      fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z)
    refine integral_atoms μ P (fun z => P (read z) * pay z)
      (fun σ z => atom σ (read z) * pay z) (fun σ => (hContacts (atom σ)).1) ?_
    intro z
    have h := congrArg (· * pay z) (spinAtomExpansion D P (read z))
    rw [Finset.sum_mul] at h
    exact h.trans (Finset.sum_congr rfl fun σ _ => mul_assoc _ _ _)
  have hReceive : receive P = ∑ σ, P σ * receive (atom σ) :=
    clockRowTest_eq_sum_atoms D H.original R hR P
  change score P = ∑ σ, P σ * score (atom σ)
  simp_rw [hScore]
  rw [hN,hReceive]
  simp only [mul_add,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun σ _ => by ring
  · exact Finset.sum_congr rfl fun σ _ => by ring

theorem roundedClockHasDerivAt_of_atoms (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) (ζ : SourceParameters)
    (color : Fin 2) (j : ℕ) (x : ℝ)
    (atoms : ∀ σ : Fin k → SourceSpin D,
      HasDerivAt (clock.profile D ζ color ⟨k,H,sourceSpinAtomV4 D σ⟩ j)
        (roundedClockScoreV5 ζ color ⟨k,H,sourceSpinAtomV4 D σ⟩ A j x) x)
    (P : SourceTest D k) :
    HasDerivAt (clock.profile D ζ color ⟨k,H,P⟩ j)
      (roundedClockScoreV5 ζ color ⟨k,H,P⟩ A j x) x := by
  let M := sourceMesh H.original
  have hr (t : ℝ) : AdmissibleRow (M.row (clock.row D ζ color t) j) :=
    rounded_admissible _ (clock.admissible D K tag dom ζ color t) M j
  have prof : clock.profile D ζ color ⟨k,H,P⟩ j =
      fun t => ∑ σ, P σ * clock.profile D ζ color ⟨k,H,sourceSpinAtomV4 D σ⟩ j t := by
    funext t
    change rowTestValue D (M.row (clock.row D ζ color t) j) (M.tree H.original j) P =
      ∑ σ, P σ * rowTestValue D (M.row (clock.row D ζ color t) j) (M.tree H.original j) (sourceSpinAtomV4 D σ)
    rw [sourceMesh_tree_eq H.original]
    exact clockRowTest_eq_sum_atoms D H.original _ (hr t) P
  rw [prof,roundedClockScore_eq_sum_atoms D H hk A hA ζ color j x (hr x) P]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => (atoms σ).const_mul (P σ)

end SKUpper.Route.MarkedHeat
