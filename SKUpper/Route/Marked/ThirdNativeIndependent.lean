module
public import SKUpper.Route.Marked.ThirdNativeTriple
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Route.Marked.ThirdNativeTriple
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private cube_holder from SKUpper.Route.Marked.ThirdNativeTriple

def spinLaw (D : Trial) {k : ℕ} (H : HistoryTree k) : Measure (Fin k → SourceSpin D) :=
  let G := H.original
  (rawLaw (twoProbeRow D (sourceFace 0 1)) G.level G.tree).map
    (fun z i => spinAt (G.labels i) z.2)

private theorem measurable_read (D : Trial) {k : ℕ} (H : HistoryTree k) :
    Measurable (fun z : TaylorSourceRecord D H.original => fun i => spinAt (H.original.labels i) z.2) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin H.original.tree (H.original.labels i)).comp measurable_snd

theorem spinLaw_probability {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) : IsProbabilityMeasure (spinLaw D H) := by
  let G := H.original
  let _ : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 1)) G.level G.tree) :=
    (Marked.rawNormalizationV4 D K tag dom.2.1 dom.2.2 (sourceFace 0 1)).2 _ _ _
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  exact (Measure.isProbabilityMeasure_map_iff (measurable_read D H).aemeasurable).2 inferInstance

theorem spinLaw_value {D : Trial} {k : ℕ} (H : HistoryTree k) (f : SourceTest D k) :
    (∫ σ, f σ ∂spinLaw D H) = originalTestValue D (sourceFace 0 1) H.original f :=
  integral_map (measurable_read D H).aemeasurable (measurable_of_finite f).aestronglyMeasurable

theorem physical_product_three {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {I : Type} [Fintype I] [DecidableEq I] (k : I → ℕ) (H : ∀ t, HistoryTree (k t))
    (pay : Fin 3 → I) (a b : ∀ j, Fin (k (pay j))) (hne : ∀ j, a j ≠ b j)
    (f : ∀ t, SourceTest D (k t)) {R : ℝ} (hR : 0 ≤ R)
    (hread : ∀ σ : ∀ t, Fin (k t) → SourceSpin D,
      let δ := fun j => |restoredDefect D true (pairMeet (H (pay j)).original (a j,b j))
        (σ (pay j) (a j)) (σ (pay j) (b j))|
      |∏ t, f t (σ t)| ≤ R * (δ 0 * (δ 1 * δ 2))) :
    let m := fun j => (momentPower D (pairMeet (H (pay j)).original (a j,b j)) .overlap 3) ^ (1/3:ℝ)
    |∏ t, originalTestValue D (sourceFace 0 1) (H t).original (f t)| ≤ R * (m 0 * (m 1 * m 2)) := by
  intro m
  let Ω := ∀ t, Fin (k t) → SourceSpin D
  let μ := fun t => spinLaw D (H t)
  let _ (t : I) : IsProbabilityMeasure (μ t) := spinLaw_probability dom (H t)
  let P := Measure.pi μ
  let δ (j : Fin 3) (s : Fin (k (pay j)) → SourceSpin D) :=
    |restoredDefect D true (pairMeet (H (pay j)).original (a j,b j)) (s (a j)) (s (b j))|
  let g (j : Fin 3) (s : Ω) := δ j (s (pay j))
  have hm (j) : Measurable (g j) := (measurable_of_finite (δ j)).comp (measurable_pi_apply _)
  have hn (j) (s : Ω) : 0 ≤ g j s := abs_nonneg _
  have hi (j) : Integrable (fun s => (g j s)^3) P := Integrable.of_finite
  have hζ : sourceFace 0 1 = sourceAxis (fun _ => 0) 1 1 := by
    funext t
    fin_cases t <;> simp [sourceAxis,sourceFace,sourceParameter,projIcc,Fin.isValue]
  have hmoment (j) : (∫ s, (g j s)^3 ∂P) =
      momentPower D (pairMeet (H (pay j)).original (a j,b j)) .overlap 3 := by
    let t := pay j
    have hmap := measurePreserving_eval μ t
    calc
      _ = ∫ s, (δ j s)^3 ∂μ t := by
        rw [← hmap.map_eq]
        exact (integral_map hmap.measurable.aemeasurable
          (measurable_of_finite (fun s => (δ j s)^3)).aestronglyMeasurable).symm
      _ = _ := by
        rw [spinLaw_value, hζ]
        exact (sourceEndpoint_overlapMoment 3 endpoint dom (Nat.zero_lt_of_lt (a j).isLt)
          (H t).original (a j) (b j) (hne j) 1).2
  have he : (∏ t, originalTestValue D (sourceFace 0 1) (H t).original (f t)) =
      ∫ s : Ω, ∏ t, f t (s t) ∂P := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun t _ => (spinLaw_value (H t) (f t)).symm
  rw [he]
  calc
    _ ≤ ∫ s, R * (g 0 s * (g 1 s * g 2 s)) ∂P := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (Integrable.of_finite)
      exact .of_forall fun s => by simpa only [Real.norm_eq_abs] using hread s
    _ ≤ R * (m 0 * (m 1 * m 2)) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hR
      have h := cube_holder (hm 0) (hm 1) (hm 2) (hn 0) (hn 1) (hn 2) (hi 0) (hi 1) (hi 2)
      dsimp only [m]
      rw [← hmoment 0, ← hmoment 1, ← hmoment 2]
      exact h

theorem threeIndependentFactors_bound {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    (H : Fin 3 → HistoryTree 2) (colors : Fin 3 → Fin 2) :
    let m := fun j => (momentPower D (pairMeet (H j).original (0,1)) .overlap 3) ^ (1/3:ℝ)
    |∏ j, originalTestValue D (sourceFace 0 1) (H j).original
      (splitIndependentRawTest D (H j) (colors j) true).restTest| ≤ m 0 * (m 1 * m 2) := by
  intro m
  simpa only [one_mul,m,id_eq] using (physical_product_three dom endpoint (fun _ : Fin 3 => 2)
    H id (fun _ => 0) (fun _ => 1) (fun _ => by decide)
    (fun j => (splitIndependentRawTest D (H j) (colors j) true).restTest) (R := 1) zero_le_one
    (fun σ => by simp [Fin.prod_univ_three,abs_mul,splitIndependentRawTest,rawIndependentTest,pairMeet,mul_assoc]))

end SKUpper.Route.MarkedHeat.ThirdNative
