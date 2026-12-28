module
public import SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option maxHeartbeats 900000
namespace SKUpper.Marked
open private incident_pair_average measurable_readTreeTest from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open IncidentSpatial

theorem appendedOriginalSpinTestV5  (D : Trial) {k : ℕ} {H : HistoryTree k}
    (hk : 0 < k) (B : AddressedAppend H) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (P : SourceTest D k) :
    rowTestValue D R B.after.original (fun σ => P (σ ∘ B.keep.spin)) = rowTestValue D R H.original P := by
  have ht (i : Fin k) : legalAddress H.skeleton (H.skeleton.terminal i, 1) :=
    Or.inl (H.skeleton.ends i).symm
  have hkeep (i : Fin k) :
      B.keep.point (H.skeleton.terminal i, 1) = (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    calc
      _ = B.keep.point (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) := by
        rw [H.skeleton.ends i]
      _ = (B.keep.vertex (H.skeleton.terminal i), B.after.skeleton.level (B.keep.vertex (H.skeleton.terminal i))) :=
        B.keep.keep_vertex _
      _ = _ := by rw [B.keep.terminals i, B.after.skeleton.ends]
  have hbefore := sameOriginalTerminal_of_contraction H.vertices k H.skeleton H.original ⟨H.contraction⟩
  have hafter := sameOriginalTerminal_of_contraction B.after.vertices B.arity B.after.skeleton B.after.original
    ⟨B.after.contraction⟩
  have hmatch (i j : Fin k) :
      meetLevel H.original.level (H.original.labels i) (H.original.labels j) =
        meetLevel (addressedGraft B).level ((addressedGraft B).original i) ((addressedGraft B).original j) := by
    change _ = meetLevel B.after.original.level (B.after.original.labels (B.keep.spin i))
      (B.after.original.labels (B.keep.spin j))
    rw [hbefore i j, hafter (B.keep.spin i) (B.keep.spin j)]
    have he := B.keep.ancestry _ _ (ht i) (ht j)
    rw [hkeep i, hkeep j] at he
    exact he.symm
  have hm := originalMarginalV4 _ k R hr H.original (addressedGraft B) hk hmatch
  let old (z : RawSample ((D.N-1)+2) H.original.tree) :=
    fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2
  let new (z : RawSample ((D.N-1)+2) B.after.original.tree) :=
    fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (B.after.original.labels (B.keep.spin i)) z.2
  have ho : Measurable old := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin H.original.tree (H.original.labels i)).comp measurable_snd
  have hn : Measurable new := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin B.after.original.tree (B.after.original.labels (B.keep.spin i))).comp measurable_snd
  have hp : Measurable P := Measurable.of_discrete
  change (∫ z, P (new z) ∂rawLaw R B.after.original.level B.after.original.tree) =
    ∫ z, P (old z) ∂rawLaw R H.original.level H.original.tree
  rw [← integral_map hn.aemeasurable hp.aestronglyMeasurable, ← integral_map ho.aemeasurable hp.aestronglyMeasurable]
  exact congrArg (fun μ => ∫ σ, P σ ∂μ) hm.symm

theorem oldPair_featureMomentV5 (D : Trial) {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (P : SourceTest D k)
    (F : SourceSpin D → ℝ) {i j : Fin k} (ne : i ≠ j) :
    let B := A.oldPair i j ne
    rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) =
      rowTestValue D R H.original (fun σ => P σ*(F (σ i)*F (σ j))) := by
  intro B
  have hf : B.first = B.keep.spin i := (hA.1 i j ne).1
  have hs : B.second = B.keep.spin j := (hA.1 i j ne).2.1
  rw [← appendedOriginalSpinTestV5 D hk B R hr]
  apply congrArg (rowTestValue D R B.after.original)
  funext σ
  change P (σ ∘ B.keep.spin)*(F (σ B.first)*F (σ B.second)) = _
  rw [hf,hs]
  rfl

theorem rowTestValue_siteAverageV5 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (G : OriginalTree k) (F : Fin (D.N-1) → SourceTest D k) :
    rowTestValue D R G (fun σ => (∑ i, F i σ)/(D.N-1 : ℕ)) =
      (∑ i, rowTestValue D R G (F i))/(D.N-1 : ℕ) := by
  let μ := rawLaw R G.level G.tree
  let : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ G.level G.tree
    G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let f := fun i (z : RawSample ((D.N-1)+2) G.tree) => readTreeTest D G (F i) z.2
  have hi i : Integrable (f i) μ := by
    obtain ⟨C,hC⟩ := (Set.finite_range fun σ => ‖F i σ‖).bddAbove
    exact Integrable.of_bound ((measurable_readTreeTest D G (F i)).comp measurable_snd).aestronglyMeasurable
      C (.of_forall fun z => hC ⟨_,rfl⟩)
  change (∫ z, (∑ i, f i z)/(D.N-1 : ℕ) ∂μ) = (∑ i, ∫ z, f i z ∂μ)/(D.N-1 : ℕ)
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]

theorem insertedIncident_siteAverageV5 (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (P : SourceTest D k)
    (B : AddressedAppend H) (color : Fin 2) :
    rowTestValue D R B.after.original (insertedTest B P (sourcePairTest D color (fun _ => sourceRestOverlap D))) =
      (∑ i : Fin (D.N-1), rowTestValue D R B.after.original
        (nativePairPayoffV4 D B P (sourceIncidentFeature D color i))) / (D.N-1 : ℕ) := by
  rw [← rowTestValue_siteAverageV5 D R hR]
  apply congrArg (rowTestValue D R B.after.original)
  funext σ
  simp only [insertedTest,nativePairPayoffV4,incident_pair_average,← Finset.mul_sum,mul_div_assoc]

end SKUpper.Marked
