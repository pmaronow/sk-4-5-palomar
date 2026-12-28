module
public import SKUpper.Statements.III.PruneJointObservedRecordV2
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

public section
noncomputable section
open MeasureTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy FiniteObservationPruning
namespace SKUpper.Marked

private theorem fieldAlong_projectedRecord {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {T U : FiniteTerminalGenealogy d} (P : FiniteObservationPruning T U) (b : SpinAddress U)
    (x : Fin m → ℝ) (z : Records (VectorBrownianSample m) (Configuration m) T) (r : Level) :
    fieldAlong R q U b x (project P z) r = fieldAlong R q T (SKUpper.retainedAddress P b) x z r := by
  induction P generalizing x with
  | refl => rfl
  | @advance d T U P ih =>
    simp only [fieldAlong,project,SKUpper.retainedAddress]
    split
    · rfl
    · apply ih
  | fork P Q ihP ihQ =>
    cases b with
    | inl b => exact ihP b x z.1
    | inr b => exact ihQ b x z.2
  | left W P ih => exact ih b x z.1
  | right W P ih => exact ih b x z.2

theorem fixedScheduleObservedPruningV3 : FixedScheduleObservedPruningV2Statement := by
  classical
  intro m k n R hr G select hinj hk
  let orig := G.labels ∘ select
  obtain ⟨U,P,hP⟩ := SKUpper.pruneAddresses G.tree (fun b => ∃ i, orig i = b)
    ⟨orig ⟨0,hk⟩,⟨0,hk⟩,rfl⟩
  have h (i : Fin k) := (hP (orig i)).mp ⟨i,rfl⟩
  choose labels hlabels using h
  let lab : Fin k ≃ SpinAddress U := Equiv.ofBijective labels ⟨by
    intro i j e
    apply hinj
    apply G.labels.injective
    exact (hlabels i).symm.trans ((congrArg (SKUpper.retainedAddress P) e).trans (hlabels j)),by
    intro b
    obtain ⟨i,e⟩ := (hP (SKUpper.retainedAddress P b)).mpr ⟨b,rfl⟩
    exact ⟨i,SKUpper.retainedAddress_injective P ((hlabels i).trans e)⟩⟩
  let J : OriginalTree k := ⟨G.depth,U,G.level,G.schedule,lab⟩
  refine ⟨J,rfl,rfl,?_,?_⟩
  · intro i j
    change meetLevel G.level (labels i) (labels j) = meetLevel G.level (orig i) (orig j)
    rw [← hlabels i,← hlabels j,meetLevel,meetLevel,SKUpper.retainedAddress_level]
  intro l path mark
  let F := SKUpper.recordObservation R G (select ∘ path) mark
  let Q := SKUpper.recordObservation R J path mark
  let read := fun z : ObservedTreeSample m n l => (z.1,z.2.1 ∘ select,z.2.2)
  have hF : Measurable F := SKUpper.measurable_recordObservation R hr _ _ _
  have hQ : Measurable Q := SKUpper.measurable_recordObservation R hr _ _ _
  have hread : Measurable read := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_pi_apply (select i)).comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))
  have hrow := (normalizedRowLawsV3.1 m R hr).2.2.2.1
  have pr := SKUpper.rawLaw_pruning R G.level (fun T => (hrow _ _ T).1)
    (fun T => (hrow _ _ T).2 G.schedule.2.1 G.schedule.1) P
  change ((rawLaw R G.level G.tree).map F).map read = (rawLaw R G.level U).map Q
  rw [Measure.map_map hread hF,← pr,Measure.map_map hQ (measurable_id.prodMap (measurable_project P))]
  apply congrArg (fun f => (rawLaw R G.level G.tree).map f)
  funext z
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · funext i
    exact ((SKUpper.retainedAddress_spin P (labels i) z.2).trans (congrArg (fun t => spinAt
      (E := VectorBrownianSample m) (S := Configuration m) t z.2) (hlabels i))).symm
  · funext i
    exact ((fieldAlong_projectedRecord R G.level P (labels (path i)) 0 z.2 (mark i)).trans
      (congrArg (fun t => fieldAlong R G.level G.tree t 0 z.2 (mark i)) (hlabels (path i)))).symm

end SKUpper.Marked
