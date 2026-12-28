module
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.Assemblies.III.TaylorOverlapTransport
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical
namespace SKUpper.Route.RestEndpoint

open private abs_appendRestMoment from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6

def restOverlap (D : Trial) (σ τ : Configuration D.N) : ℝ :=
  overlap (D.N-1) (fun i => σ ⟨i.val,by omega⟩) (fun i => τ ⟨i.val,by omega⟩)

theorem restOverlap_atEndpoint (D : Trial) (color : Fin 2) (σ τ : SourceSpin D) :
    restOverlap D (sourcePhysicalSpin D color σ) (sourcePhysicalSpin D color τ) = sourceRestOverlap D σ τ := by
  simp only [restOverlap,sourcePhysicalSpin,Fin.is_lt,dite_eq_left,sourceRestOverlap]

theorem original_endpoint_integral {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (hk : 0 < k)
    (f : (Fin k → Configuration D.N) → ℝ) :
    originalTestValue D (sourceFace 0 1) G (fun σ => f (fun i => sourcePhysicalSpin D 1 (σ i))) =
      ∫ σ, f σ ∂physicalSpinsLaw D G := by
  let read (y : Marked.RawSample ((D.N-1)+2) G.tree) (i : Fin k) :=
    sourcePhysicalSpin D 1 (spinAt (G.labels i) y.2)
  have hm : Measurable read := Measurable.of_eval fun i =>
    (measurable_of_finite (sourcePhysicalSpin D 1)).comp
      ((measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  have hζ : sourceFace 0 1 = sourceAxis (fun _ => 0) 1 1 := by
    ext i
    fin_cases i <;> simp [sourceAxis,sourceFace,sourceParameter,projIcc,Fin.isValue]
  rw [← (physicalSourceEndpointClosedV3 D K tag dom k G hk 1).2.1]
  unfold sourcePhysicalSpinsLaw
  rw [integral_map hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  rw [hζ]
  rfl

def protectedRestClip {D : Trial} {k : ℕ} (q : Level) (a b : Fin k)
    (σ : Fin k → Configuration D.N) : ℝ :=
  clip (endpointWidth D.N) (restOverlap D (σ a) (σ b) - expectedSelfOverlap D q) - clipMean D q

def markedRestProduct {D : Trial} {k : ℕ} (G : OriginalTree k) (a b : Fin k × Fin k)
    (σ : Fin k → Configuration D.N) : ℝ :=
  (restOverlap D (σ a.1) (σ a.2) - extendedMean D (pairMeet G a)) *
    (restOverlap D (σ b.1) (σ b.2) - extendedMean D (pairMeet G b))

theorem restCovariance_eq_physical {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level) :
    let G := X.history.original
    let f := protectedRestClip (D:=D) q (X.original 2) (X.original 3)
    let h := markedRestProduct (D:=D) G X.first X.second
    let μ := physicalSpinsLaw D G
    restCovarianceAt X.history
      (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X false) 1 =
      (∫ σ, f σ * h σ ∂μ) - (∫ σ, f σ ∂μ) * ∫ σ, h σ ∂μ := by
  intro G f h μ
  have hk : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  rw [← original_endpoint_integral dom G hk (fun σ => f σ * h σ),
      ← original_endpoint_integral dom G hk f, ← original_endpoint_integral dom G hk h]
  simp only [restCovarianceAt,rawProtectedTest,protectedRestClip,appendRestMoment,restoredDefect,
    Bool.false_eq_true,ite_false,markedRestProduct,pairMeet,sourceDefect,f,h,G,restOverlap_atEndpoint]
  rfl

theorem pairedRestPayoff_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D) (q : Level)
    (A : ConnectedAppends D 4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    |pairedRestPayoffV6 q A u v| ≤ 96 * endpointWidth D.N := by
  let X := A.summand u v
  let G := X.history.original
  let R := twoProbeRow D (sourceFace 0 1)
  let μ := rawLaw R G.level G.tree
  have hr := (Marked.physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceFace 0 1)
  let _ : IsProbabilityMeasure μ := (Marked.normalizedRowLawsV3.1 _ R hr).2.2.2.2.2.2.2
    _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let f : SourceTest D X.arity := fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
  let h := appendRestMoment (D:=D) X false
  let E := originalTestValue D (sourceFace 0 1) G
  have hb (P : SourceTest D X.arity) (C : ℝ) (hh : ∀ σ, |P σ| ≤ C) : |E P| ≤ C := by
    change |∫ y, P (fun i => spinAt (G.labels i) y.2) ∂μ| ≤ C
    rw [← Real.norm_eq_abs]
    have he : ∀ᵐ y ∂μ, ‖P (fun i => spinAt (G.labels i) y.2)‖ ≤ C :=
      .of_forall fun y => by simpa only [Real.norm_eq_abs] using hh (fun i => spinAt (G.labels i) y.2)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const he
  have hf σ : |f σ| ≤ 2 * endpointWidth D.N := rawProtectedTest_abs_le D q false _ _
  have hh σ : |h σ| ≤ 4 := abs_appendRestMoment X σ
  have hprod := hb (fun σ => f σ * h σ) ((2 * endpointWidth D.N) * 4) (fun σ => by
    rw [abs_mul]
    exact mul_le_mul (hf σ) (hh σ) (abs_nonneg _) (by unfold endpointWidth; positivity))
  have hsep := mul_le_mul (hb f _ hf) (hb h _ hh) (abs_nonneg _) (by unfold endpointWidth; positivity)
  change |scalarSourceCumulant D X 0 1 * (E (fun σ => f σ * h σ) - E f * E h)| ≤ _
  rw [abs_mul]
  have hcov := (abs_sub (E (fun σ => f σ * h σ)) (E f * E h)).trans (add_le_add hprod (by simpa only [abs_mul] using hsep))
  calc
    _ ≤ 6 * (((2 * endpointWidth D.N) * 4) + (2 * endpointWidth D.N) * 4) :=
      mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar X) hcov (abs_nonneg _) (by norm_num)
    _ = _ := by ring

end SKUpper.Route.RestEndpoint
