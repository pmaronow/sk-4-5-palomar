module
public import SKUpper.Route.Marked.NativeFiveLinear
public import SKUpper.MarkedAdapters.RankedLegalCongruenceV5
import all SKUpper.MarkedAdapters.RankedRecordFubiniV5
import all SKUpper.Marked.GenealogyRanks
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
namespace SKUpper.Marked.IncidentSpatial
open SKUpper.Route.MarkedHeat
open private branch_iterated from SKUpper.MarkedAdapters.RankedRecordFubiniV5
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks

def graftSlotsV5 {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (recv : AddressedAppend H → ℝ) (ind : ℝ → ℝ) : RankedSourceTests H.vertices k where
  oldPair i j := if h : i ≠ j then recv (A.oldPair i j h) else 0
  oldFresh i b := recv (A.oldFresh i b)
  separate a b := recv (A.separate a b)
  same b := recv (A.same b)
  branch b w := recv (A.branch b w)
  independent := ind

theorem expectRanked_eq_nativeFive {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (A : AddressedSource D H)
    (F : Ω → RankedSourceTests H.vertices k) (pay : AddressedAppend H → ℝ)
    (hj : JointRankIntegrableV5 μ D H.skeleton F)
    (h : LegalRankAgreementV5 D H.skeleton (expectRankedV5 μ F) (graftSlotsV5 A pay (fun _ => 0))) :
    NativePayIntegrable A pay ∧ rankedSourceEvaluation D H.skeleton (expectRankedV5 μ F) = nativeFiveSum D A pay := by
  let ω := addressRankMeasure D H.skeleton
  let τ := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure τ := SKUpper.Marked.freeRanks_finite D
  let legal : Set (AddressChoice H.vertices) := {a | legalChoice D H.skeleton a}
  let ranks := Ioo 0 (1-D.s)
  have hl : MeasurableSet legal := measurable_legalChoice D H.skeleton
  have hr : MeasurableSet ranks := measurableSet_Ioo
  have la : ∀ᵐ a ∂ω, a ∈ legal := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have wa : ∀ᵐ w ∂τ, w ∈ ranks := ae_restrict_mem hr
  have aa : ∀ᵐ z ∂ω.prod ω, z ∈ legal ×ˢ legal := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hl.prod hl)).mpr
    filter_upwards [la] with a ha
    filter_upwards [la] with b hb
    exact ⟨ha,hb⟩
  have aw : ∀ᵐ z ∂ω.prod τ, z ∈ legal ×ˢ ranks := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hl.prod hr)).mpr
    filter_upwards [la] with a ha
    filter_upwards [wa] with w hw
    exact ⟨ha,hw⟩
  have hp : NativePayIntegrable A pay := by
    constructor
    · intro i
      exact (hj.oldFresh i).integral_prod_right.congr (la.mono fun a ha => h.oldFresh i a ha)
    · exact hj.separate.integral_prod_right.congr (aa.mono fun z hz => h.separate _ _ hz.1 hz.2)
    · apply hj.same.integral_prod_right.congr
      filter_upwards [la] with a ha
      rw [integral_const_mul]
      exact congrArg (_ * ·) (h.same a ha)
    · apply hj.branch.integral_prod_right.congr
      filter_upwards [aw] with p hp
      by_cases e : (choiceAddress D H.skeleton p.1).2 < freeQuantile D p.2
      · simp only [ite_eq_left e]
        exact h.branch _ _ hp.1 hp.2 e
      · simp [e]
  refine ⟨hp,(h.evaluation hk).trans ?_⟩
  let S := graftSlotsV5 A pay (fun _ => 0)
  have old (i l : Fin k) : (if i=l then 0 else S.oldPair i l) =
      (if ne : i ≠ l then pay (A.oldPair i l ne) else 0) := by
    by_cases ne : i=l <;> simp [S,graftSlotsV5,ne]
  have hf := branch_iterated D H.skeleton S hp.future
  have hs := (integral_prod (fun p => pay (A.separate p.1 p.2)) hp.separate).symm
  change rankedSourceEvaluation D H.skeleton S = _
  simp only [rankedSourceEvaluation,old,hf,nativeFiveSum]
  simp only [S,graftSlotsV5,hs,integral_zero,mul_zero,add_zero]
  rfl

end SKUpper.Marked.IncidentSpatial
