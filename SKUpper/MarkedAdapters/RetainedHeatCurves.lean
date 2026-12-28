module
public import SKUpper.Marked.Mesh
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open Filter MeasureTheory Set QuantitativePaper
open scoped Topology
namespace SKUpper.Marked

def sourceMesh {k : ℕ} (G : OriginalTree k) : RetainedMesh (Set.range (fun j : Fin (G.depth+1) => G.level j)) :=
  upperMesh _ (Set.finite_range _)

theorem rounded_root_value {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) :
    Tendsto (fun j => rootNormalizer (M.row R j)) atTop (𝓝 (rootNormalizer R)) :=
  SKUpper.tendsto_rootNormalizer_rounded R hr M

theorem rounded_spin_one (D : Trial) {k : ℕ} (G : OriginalTree k)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) :
    rowTestValue D (M.row R j) (M.tree G j) (fun _ => 1) = 1 := by
  let T := M.tree G j
  have h := normalizedRowLawsV3.1 _ _ (SKUpper.admissible_rounded R hr M j)
  have : IsProbabilityMeasure (rawLaw (M.row R j) T.level T.tree) :=
    h.2.2.2.2.2.2.2 _ _ _ T.schedule.2.1 T.schedule.1 T.schedule.2.2
  change (∫ _ , (1 : ℝ) ∂rawLaw (M.row R j) T.level T.tree) = 1
  simp

private theorem spin_read_integral (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (path : Fin 0 → Fin k) (mark : Fin 0 → Level) :
    (∫ z, P z.2.1 ∂observedTreeLaw R G path mark) = rowTestValue D R G P := by
  let f := SKUpper.recordObservation R G path mark
  have hf : Measurable f := SKUpper.measurable_recordObservation R hr G path mark
  have h : Measurable (P : (Fin k → SourceSpin D) → ℝ) := Measurable.of_discrete
  have ht : Measurable (fun z : ObservedTreeSample ((D.N-1)+2) k 0 => P z.2.1) :=
    h.comp (measurable_fst.comp measurable_snd)
  change (∫ z, P z.2.1 ∂(rawLaw R G.level G.tree).map f) = _
  exact integral_map hf.aemeasurable ht.aestronglyMeasurable

theorem rounded_spin_test_value (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) :
    Tendsto (fun j => rowTestValue D (M.row R j) (M.tree G j) P)
      atTop (𝓝 (rowTestValue D R G P)) := by
  let path : Fin 0 → Fin k := Fin.elim0
  let mark : Fin 0 → Level := Fin.elim0
  let f := fun z : ObservedTreeSample ((D.N-1)+2) k 0 => P z.2.1
  have hp : Measurable (P : (Fin k → SourceSpin D) → ℝ) := Measurable.of_discrete
  have hf : Measurable f := hp.comp (measurable_fst.comp measurable_snd)
  have hb : ∃ C : ℝ, ∀ z, |f z| ≤ C := by
    obtain ⟨C,hC⟩ := (Set.finite_range (fun z => |P z|)).bddAbove
    exact ⟨C,fun z => hC ⟨z.2.1,rfl⟩⟩
  have h := (compensatedSourceMarkedLimitWithAtoms_of_deps.2.1) _ k 0 R hr G path mark fixed M f hf
    (fun _ σ => by change Continuous (fun _ : Fin 0 → _ => P σ); exact continuous_const) hb
  have eq (j : ℕ) := spin_read_integral D (M.tree G j) P (M.row R j) (SKUpper.admissible_rounded R hr M j)
    path (M.round j ∘ mark)
  change Tendsto (fun j => ∫ z, P z.2.1 ∂observedTreeLaw (M.row R j) (M.tree G j) path (M.round j ∘ mark))
    atTop (𝓝 (∫ z, P z.2.1 ∂observedTreeLaw R G path mark)) at h
  simpa only [eq,spin_read_integral D G P R hr path mark] using h

theorem rounded_numerator_value (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) :
    Tendsto (fun j => rootNormalizer (M.row R j) * rowTestValue D (M.row R j) (M.tree G j) P)
      atTop (𝓝 (rootNormalizer R * rowTestValue D R G P)) :=
  (rounded_root_value R hr M).mul (rounded_spin_test_value D G P R hr M)

end SKUpper.Marked
