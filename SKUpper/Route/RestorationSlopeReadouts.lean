module
public import SKUpper.Route.RestorationNativeSections
import SKUpper.Marked.RankedSchedule
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Route.FusionUnitScheduledIntegration
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route.RestorationSlope
open Marked
open Marked.NativeSchedule

open private SKUpper.Route.measurable_withinMove_on_shape from SKUpper.Route.ScheduledSignedOuterSections
open private SKUpper.Route.sample_canonical canonical_canonical from SKUpper.Route.FusionUnitScheduledIntegration
open private measurable_expectedSelfOverlapV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

structure SplitTestOn {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) where
  scalar : I × (Fin k → SourceSpin D) → ℝ
  rest : I × (Fin k → SourceSpin D) → ℝ
  scalar_borel : Measurable scalar
  rest_borel : Measurable rest

namespace SplitTestOn

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial} {F : HistoryFamily I k}

def test (Q : SplitTestOn D F) (x : I) : SplitRawTreeTest D :=
  ⟨k,F.history x,fun σ => Q.scalar (x,σ),fun σ => Q.rest (x,σ)⟩

theorem originalValue_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters)
    (P : I × (Fin k → SourceSpin D) → ℝ) (hp : Measurable P) :
    Measurable (fun x : I => originalTestValue D ζ (F.history x).original (fun σ => P (x,σ))) := by
  let G := F.ref.original
  let R := twoProbeRow D ζ
  let hR := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 ζ
  let κ := F.recordKernel R hR
  let _ : IsMarkovKernel κ := ⟨fun x => by
    change IsProbabilityMeasure (F.recordKernel R hR x)
    rw [HistoryFamily.recordKernel_apply]
    let T := (F.history x).original
    exact (rawNormalizationV4 D K tag dom.2.1 dom.2.2 ζ).2
      T.depth T.level T.tree T.schedule.2.1 T.schedule.1 T.schedule.2.2⟩
  let read (z : RawSample ((D.N-1)+2) G.tree) (i : Fin k) : SourceSpin D := spinAt (G.labels i) z.2
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have h : Measurable (fun x : I => ∫ z, P (x,read z) ∂κ x) :=
    (hp.comp (measurable_fst.prodMk (hr.comp measurable_snd))).stronglyMeasurable.integral_kernel_prod_right'.measurable
  exact h

theorem value_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (Q : SplitTestOn D F) (t : ℝ) :
    Measurable (fun x => (Q.test x).value t) :=
  (originalValue_measurable (F := F) dom (sourceFace 0 0) Q.scalar Q.scalar_borel).mul
    (originalValue_measurable (F := F) dom (sourceFace 0 t) Q.rest Q.rest_borel)

theorem defect_measurable (D : Trial) (full : Bool) :
    Measurable (fun z : Level × (SourceSpin D × SourceSpin D) => restoredDefect D full z.1 z.2.1 z.2.2) := by
  cases full
  · exact ((measurable_of_finite fun z : SourceSpin D × SourceSpin D =>
      sourceRestOverlap D z.1 z.2).comp measurable_snd).sub
      ((measurable_extendedMean D).comp measurable_fst)
  · exact ((measurable_of_finite fun z : SourceSpin D × SourceSpin D =>
      sourceFullOverlap D 1 z.1 z.2).comp measurable_snd).sub
      ((measurable_expectedSelfOverlapV6 D).comp measurable_fst)

set_option backward.isDefEq.respectTransparency true in
private theorem cellValue_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (Q : SplitTestOn D F)
    {l : MoveSlot F.ref.vertices k} {c : Patterns D F l}
    (C : @MoveCell I _ k D F l c) (color : Fin 2) (full : Bool) (t : ℝ) :
    Measurable (fun p : PatternFiber c => ((Q.test p.val.1).insert (C.append p) color full).value t) := by
  let Ω := PatternFiber c × (Fin C.template.arity → SourceSpin D)
  let keep (z : Ω) : I × (Fin k → SourceSpin D) :=
    (z.1.val.1,z.2 ∘ C.template.keep.spin)
  let pair (z : Ω) : SourceSpin D × SourceSpin D :=
    (z.2 C.template.first,z.2 C.template.second)
  let level (z : Ω) : Level := C.relevel z.1
    (pairMeet C.template.after.original (C.template.first,C.template.second))
  have hkeep : Measurable keep := (measurable_subtype_coe.fst.comp measurable_fst).prodMk
    ((measurable_of_finite fun σ : Fin C.template.arity → SourceSpin D =>
      σ ∘ C.template.keep.spin).comp measurable_snd)
  have hp : Measurable pair := (measurable_of_finite fun σ : Fin C.template.arity → SourceSpin D =>
    (σ C.template.first,σ C.template.second)).comp measurable_snd
  have hl : Measurable level := (C.measured _).comp measurable_fst
  let S (z : Ω) := sourcePairTest D color (fun _ _ _ => 1) 0 (pair z).1 (pair z).2
  let T (z : Ω) := restoredDefect D full (level z) (pair z).1 (pair z).2
  have hs : Measurable S := (measurable_of_finite fun σ : SourceSpin D × SourceSpin D =>
    sourcePairTest D color (fun _ _ _ => 1) 0 σ.1 σ.2).comp hp
  have ht : Measurable T := by
    cases full
    · change Measurable (fun z : Ω =>
        sourceRestOverlap D (pair z).1 (pair z).2 - extendedMean D (level z))
      exact ((measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
        sourceRestOverlap D a.1 a.2).comp hp).sub ((measurable_extendedMean D).comp hl)
    · change Measurable (fun z : Ω =>
        sourceFullOverlap D 1 (pair z).1 (pair z).2 - expectedSelfOverlap D (level z))
      exact ((measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
        sourceFullOverlap D 1 a.1 a.2).comp hp).sub ((measurable_expectedSelfOverlapV6 D).comp hl)
  have hS := originalValue_measurable (I := PatternFiber c) (k := C.template.arity) (F := C.output)
    dom (sourceFace 0 0) (fun z => Q.scalar (keep z) * S z) ((Q.scalar_borel.comp hkeep).mul hs)
  have hT := originalValue_measurable (I := PatternFiber c) (k := C.template.arity) (F := C.output)
    dom (sourceFace 0 t) (fun z => Q.rest (keep z) * T z) ((Q.rest_borel.comp hkeep).mul ht)
  exact hS.mul hT

end SplitTestOn

section Schedule

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {F : HistoryFamily I k} (choices : SourceChoices D) (Q : SplitTestOn D F)

def insertedValue (color : Fin 2) (full : Bool) (t : ℝ) (x : I)
    (v : WithinMove (F.history x).vertices k) : ℝ :=
  ((Q.test x).insert (v.apply (sourceAt choices F x)) color full).value t

theorem insertedValue_slot_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (color : Fin 2) (full : Bool) (t : ℝ)
    (l : MoveSlot F.ref.vertices k) :
    Measurable (fun p : I × (ℝ × ℝ) => insertedValue choices Q color full t p.1 (l.sample p.2)) := by
  let _ := Fintype.ofFinite (Patterns D F l)
  let cellSet (c : Patterns D F l) : Set (I × (ℝ × ℝ)) := {p | l.pattern D F p = c.val}
  let piece (c : Patterns D F l) (p : I × (ℝ × ℝ)) : ℝ :=
    if hp : p ∈ cellSet c then
      ((Q.test p.1).insert ((cellOf choices c).append ⟨p,hp⟩) color full).value t
    else 0
  have hPiece (c : Patterns D F l) : Measurable (piece c) := by
    have hc : MeasurableSet (cellSet c) :=
      measurableSet_eq_fun (l.measurable_pattern D F) measurable_const
    apply measurable_of_restrict_of_restrict_compl hc
    · change Measurable (fun p : PatternFiber c => piece c p.val)
      simp_rw [show ∀ p : PatternFiber c, piece c p.val =
          ((Q.test p.val.1).insert ((cellOf choices c).append p) color full).value t from
        fun p => dite_eq_left p.property]
      exact SplitTestOn.cellValue_measurable dom Q (cellOf choices c) color full t
    · let outside : Set (I × (ℝ × ℝ)) := (cellSet c)ᶜ
      change Measurable (fun p : outside => piece c p.val)
      simp_rw [show ∀ p : outside, piece c p.val = 0 from fun p => dite_eq_right p.property]
      exact measurable_const
  have hSum : Measurable (fun p => ∑ c : Patterns D F l, piece c p) :=
    Finset.measurable_fun_sum _ (fun c _ => hPiece c)
  have he (p : I × (ℝ × ℝ)) :
      (∑ c : Patterns D F l, piece c (p.1,l.canonical p.2)) =
        insertedValue choices Q color full t p.1 (l.sample p.2) := by
    let y := (p.1,l.canonical p.2)
    let c := pointPattern D F l y
    have hy : y ∈ cellSet c := rfl
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · change piece c y = _
      simp only [piece,dite_eq_left hy,insertedValue]
      rw [← sample_canonical l p.2]
      rw [sourceAt_sample choices c ⟨y,hy⟩ (canonical_canonical l p.2)]
    · intro b _ hb
      exact dite_eq_right (fun h => hb (Subtype.ext h.symm))
  convert hSum.comp (measurable_fst.prodMk ((measurable_canonical l).comp measurable_snd)) using 1
  funext p
  exact (he p).symm

theorem connectedInsert_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (positive : 0 < k)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    Measurable (fun x => withinMoveIntegral (D := D) (F.history x)
      (insertedValue choices Q color full t x)) :=
  measurable_withinMove_on_shape D F.scheduledSkeleton positive (insertedValue choices Q color full t)
    (insertedValue_slot_measurable choices Q dom color full t)

end Schedule

end SKUpper.Route.RestorationSlope
