module
public import UPhysicalSourceEndpoint
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.OriginalThermalForkLawV6
import all SKUpper.Native.PhysicalSummandForkMarginals
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy
  QuantitativePaper QuantitativeFollowup SKUpper
open SKUpper.Marked

namespace SKSharp

open private rawLaw_map_thermalForkEntryV6 from SKUpper.Assemblies.III.OriginalThermalForkLawV6
open private replicaLaw_map_thermalForkV6 from SKUpper.Assemblies.III.OriginalThermalSquaresV6
open private enteringSelf_physicalLawForkEntrance from SKUpper.Native.PhysicalSummandForkMarginals

theorem actualRawFork_eq_native {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} (G : OriginalTree k) (i j : Fin k) (hne : i ≠ j) :
    let R := physicalRow D
    let a := G.labels i
    let b := G.labels j
    let q := pairMeet G (i, j)
    (rawLaw R G.level G.tree).map (fun y =>
      (rawThermalEntryV3 R G.level G.tree a b y, rawThermalDrawV3 a b y)) =
        physicalNativeForkState D q ⊗ₘ (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) := by
  intro R a b q
  have hR := physicalSourceRow_admissible D
  have hentry : (rawLaw R G.level G.tree).map (rawThermalEntryV3 R G.level G.tree a b) =
      physicalSourceForkState D q :=
    rawLaw_map_thermalForkEntryV6 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree a b
  have hState := physicalSourceForkState_eq_native D hρ q
  have hArm : thermalPairFromV3 R q = physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q := by
    ext z s hs
    let _ := rowTerminalFromV3_markov R hR q
    change (thermalPairFromV3 R q) z s = (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) z s
    rw [thermalPairFromV3, Kernel.prod_apply, Kernel.prod_apply,
      physicalRowTerminalFromV3_eq_receivingSpinKernel D hρ]
    rfl
  have h := rawLaw_map_thermalForkV6 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree a b
    (fun hab => hne (G.labels.injective hab))
  change _ = (rawLaw R G.level G.tree).map (rawThermalEntryV3 R G.level G.tree a b) ⊗ₘ
    thermalPairFromV3 R q at h
  rw [h, hentry, hState, hArm]

theorem actualSummand_map_thermalFork {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (anchor mate : Fin k) (slot : Fin 3)
    (hne : (X.pair anchor mate slot).1 ≠ (X.pair anchor mate slot).2) :
    let ab := X.pair anchor mate slot
    let q := pairMeet X.history.original ab
    (physicalSummandLaw D X anchor mate).map (fun y =>
      ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)) =
        physicalNativeForkState D q ⊗ₘ (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) := by
  intro ab q
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original anchor else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original anchor, X.original mate)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  let proj : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)
  have hproj : Measurable proj :=
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  have hpath : path slot = ab.1 := by fin_cases slot <;> rfl
  have hmark : mark slot = q := by fin_cases slot <;> rfl
  have heq : proj ∘ read = fun y => (rawThermalEntryV3 R G.level G.tree (G.labels ab.1) (G.labels ab.2) y,
      rawThermalDrawV3 (G.labels ab.1) (G.labels ab.2) y) := by
    funext y
    change ((y.1, fieldAlong R G.level G.tree (G.labels (path slot)) 0 y.2 (mark slot)), _) = _
    rw [hpath, hmark]
    rfl
  change ((rawLaw R G.level G.tree).map read).map proj = _
  rw [Measure.map_map hproj hread, heq]
  exact actualRawFork_eq_native hρ G ab.1 ab.2 hne

theorem actualSummand_thermalSquare_eq {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (anchor mate : Fin k) (slot : Fin 3)
    (hne : (X.pair anchor mate slot).1 ≠ (X.pair anchor mate slot).2) :
    let ab := X.pair anchor mate slot
    let q := pairMeet X.history.original ab
    (∫ y, (physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) .thermal)^2
      ∂physicalSummandLaw D X anchor mate) = physicalThermalSquare D q := by
  intro ab q
  let read : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ := fun y =>
    (overlap D.N y.2.1 y.2.2 - enteringSelf D q y.1.1 y.1.2)^2
  have hF : Measurable F :=
    (((measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp
      measurable_snd).sub ((measurable_enteringSelf_uncurry D q).comp measurable_fst)).pow_const 2
  have hrep : Measurable (fun y : Sample D × (Configuration D.N × Configuration D.N) =>
      (physicalLawForkEntrance D q y.1, y.2)) :=
    ((measurable_physicalLawForkEntrance D q).comp measurable_fst).prodMk measurable_snd
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X anchor mate).map read :=
      (integral_map hread.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D q).map (fun y => (physicalLawForkEntrance D q y.1, y.2)) := by
      rw [actualSummand_map_thermalFork hρ X anchor mate slot hne,
        replicaLaw_map_thermalForkV6]
    _ = physicalThermalSquare D q := by
      rw [integral_map hrep.aemeasurable hF.aestronglyMeasurable]
      simp only [F, ← enteringSelf_physicalLawForkEntrance D q, physicalThermalSquare]

end SKSharp
