module
public import SKUpper.Route.Marked.TiedFirstRankGeometry
import all SKUpper.Route.TaggedTiedFourOldSeparatePrice
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route.TiedFirstRank

open TaggedEarlierV3
open private tiedFourRankName_embedding from SKUpper.Route.TaggedTiedFourOldSeparatePrice

set_option backward.isDefEq.respectTransparency false

local instance addressChoiceSingle (v : ℕ) : MeasurableSingletonClass (AddressChoice v) :=
  ⟨by
    intro b
    rcases b with a | a
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inl_image
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inr_image⟩

abbrev tailRanks (D : Trial) (p : Level) : Measure ℝ :=
  (freeRanks D.s).restrict {w | p < freeQuantile D w}

instance tailRanks_finite (D : Trial) (p : Level) : IsFiniteMeasure (tailRanks D p) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  infer_instance

variable {D : Trial} {p : Level}

abbrev coneRanks (A : protectedAppendsChoice D p p) : Measure (AddressChoice A.val.base.vertices) :=
  (addressRankMeasure D A.val.base.skeleton).restrict (cone A)

theorem ae_strictTail (D : Trial) (p : Level) :
    ∀ᵐ w ∂tailRanks D p, p < freeQuantile D w :=
  ae_restrict_mem ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi)

private theorem measurableEmbedding_rankChoice (A : protectedAppendsChoice D p p) (i : Fin 4) :
    MeasurableEmbedding (rankChoice A i) :=
  tiedFourRankName_embedding (A.val.base.skeleton.terminal i)

theorem integral_cone (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (F : AddressChoice A.val.base.vertices → ℝ)
    (hf : ∀ i, Integrable (fun w => F (rankChoice A i w)) (tailRanks D p)) :
    (∫ a, F a ∂coneRanks A) =
      (3 * cdf D p) * F (tagChoice A) + ∑ i, ∫ w, F (rankChoice A i w) ∂tailRanks D p := by
  let ν := tailRanks D p
  let R (i : Fin 4) := ν.map (rankChoice A i)
  let atom := ENNReal.ofReal (3 * cdf D p) • Measure.dirac (tagChoice A)
  have hmeasure : coneRanks A = atom + ∑ i, R i := tiedFour_originalConeRankMeasure hp A hatom
  have hAtom : Integrable F atom :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hR (i : Fin 4) : Integrable F (R i) :=
    (measurableEmbedding_rankChoice A i).integrable_map_iff.2 (hf i)
  rw [hmeasure,integral_add_measure hAtom (integrable_finsetSum_measure.mpr (fun i _ => hR i))]
  have hm : 0 ≤ 3 * cdf D p :=
    mul_nonneg (by norm_num) (Paper.parisiCDF_nonneg _ _)
  rw [integral_finsetSum_measure (fun i _ => hR i)]
  dsimp only [atom]
  rw [integral_smul_measure,ENNReal.toReal_ofReal hm,integral_dirac,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (measurableEmbedding_rankChoice A i).integral_map F

theorem integral_eq_cone_of_off_cone (A : protectedAppendsChoice D p p)
    (F : AddressChoice A.val.base.vertices → ℝ)
    (hzero : ∀ a, legalChoice D A.val.base.skeleton a → a ∉ cone A → F a = 0) :
    (∫ a, F a ∂addressRankMeasure D A.val.base.skeleton) = ∫ a, F a ∂coneRanks A := by
  rw [← integral_indicator (measurableSet_cone A)]
  apply integral_congr_ae
  filter_upwards [(addressRankMeasureLaw D A.val.base.vertices 4 A.val.base.skeleton (by decide)).2.1] with a ha
  by_cases h : a ∈ cone A
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,hzero a ha h]

theorem integral_integral_eq_cone_of_off_cone (A : protectedAppendsChoice D p p)
    (F : AddressChoice A.val.base.vertices → AddressChoice A.val.base.vertices → ℝ)
    (hLeft : ∀ a b, a ∉ cone A → F a b = 0)
    (hRight : ∀ a b, b ∉ cone A → F a b = 0) :
    (∫ a, ∫ b, F a b ∂addressRankMeasure D A.val.base.skeleton
      ∂addressRankMeasure D A.val.base.skeleton) = ∫ a, ∫ b, F a b ∂coneRanks A ∂coneRanks A := by
  rw [integral_eq_cone_of_off_cone A _ (fun a _ ha => by simp [hLeft a _ ha])]
  congr 1
  funext a
  exact integral_eq_cone_of_off_cone A _ (fun b _ hb => hRight a b hb)

end SKUpper.Route.TiedFirstRank
