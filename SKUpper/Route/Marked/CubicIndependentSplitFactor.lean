module
public import SKUpper.Route.Marked.CubicIndependentRelabel
public import SKUpper.Route.Marked.CubicSplitRankRelabel
import SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route.MarkedHeat

open Marked.NativeSchedule

theorem IndependentRankCertificate.raw_meet {H : HistoryTree 2} {q : Level} {w : ℝ}
    (P : IndependentRankCertificate H q w) :
    meetLevel H.original.level (H.original.labels 0) (H.original.labels 1) = q :=
  (sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ 0 1).trans P.meet

theorem splitIndependent_factor_relabel {D : Trial} {H J : HistoryTree 2}
    {q : Level} {w v : ℝ}
    (P : IndependentRankCertificate H q w) (Q : IndependentRankCertificate J q v)
    (color : Fin 2) (full : Bool) :
    SplitFactorRelabel (splitIndependentRawTest D H color full)
      (splitIndependentRawTest D J color full) := by
  obtain ⟨R, hspin, _⟩ := independentRankCertificate_relabel_exists P Q
  refine ⟨R, ?_, ?_⟩ <;> intro σ <;>
    simp only [splitIndependentRawTest, rawIndependentTest, P.raw_meet, Q.raw_meet, hspin] <;> rfl

theorem splitIndependentRelabel_of_geometry {D : Trial} (A : SourceChoices D)
    (geometry : AllGeometry A) : SplitIndependentRelabelOn A := by
  intro X Y color full w hw
  exact splitIndependent_factor_relabel
    (independentRankCertificate_of_source _ (geometry X.arity X.history) w hw)
    (independentRankCertificate_of_source _ (geometry Y.arity Y.history) w hw) color full

end SKUpper.Route.MarkedHeat
