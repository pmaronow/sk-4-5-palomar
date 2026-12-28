module
public import SKUpper.Marked.GenealogyRanks
public import SKUpper.MarkedAdapters.RankedRecordFubiniV5

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativePaper
open scoped Classical BigOperators
namespace SKUpper.Marked

structure LegalRankAgreementV5 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F G : RankedSourceTests v k) : Prop where
  oldPair : ∀ i j, i ≠ j → F.oldPair i j = G.oldPair i j
  oldFresh : ∀ i a, legalChoice D T a → F.oldFresh i a = G.oldFresh i a
  separate : ∀ a b, legalChoice D T a → legalChoice D T b → F.separate a b = G.separate a b
  same : ∀ a, legalChoice D T a → F.same a = G.same a
  branch : ∀ a w, legalChoice D T a → w ∈ Ioo 0 (1-D.s) →
    (choiceAddress D T a).2 < freeQuantile D w → F.branch a w = G.branch a w
  independent : ∀ w ∈ Ioo 0 (1-D.s), F.independent w = G.independent w

theorem LegalRankAgreementV5.evaluation {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {F G : RankedSourceTests v k} (h : LegalRankAgreementV5 D T F G) (hk : 0 < k) :
    rankedSourceEvaluation D T F = rankedSourceEvaluation D T G := by
  let ω := addressRankMeasure D T
  let τ := freeRanks D.s
  have hb : ∀ᵐ a ∂ω, legalChoice D T a := (addressRankMeasureLaw D _ _ T hk).2.1
  have hr : ∀ᵐ w ∂τ, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  have ho (i j) : (if i=j then 0 else F.oldPair i j) = if i=j then 0 else G.oldPair i j := by
    by_cases e : i=j <;> simp [e,h.oldPair]
  have hf (i) : (∫ a, F.oldFresh i a ∂ω) = ∫ a, G.oldFresh i a ∂ω :=
    integral_congr_ae (hb.mono (fun a ha => h.oldFresh i a ha))
  have hs : (∫ a, ∫ b, F.separate a b ∂ω ∂ω) = ∫ a, ∫ b, G.separate a b ∂ω ∂ω :=
    integral_congr_ae (hb.mono (fun a ha => integral_congr_ae (hb.mono (fun b hbb => h.separate a b ha hbb))))
  have hc : (∫ a, cdf D (choiceAddress D T a).2 * F.same a ∂ω) =
      ∫ a, cdf D (choiceAddress D T a).2 * G.same a ∂ω :=
    integral_congr_ae (hb.mono (fun a ha => congrArg (_ * ·) (h.same a ha)))
  have hj : (∫ a, ∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂τ ∂ω) =
      ∫ a, ∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, G.branch a w ∂τ ∂ω := by
    apply integral_congr_ae
    filter_upwards [hb] with a ha
    apply integral_congr_ae
    have hm : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem hm] with w hw hi
    exact h.branch a w ha hw hi
  have hi : (∫ w, F.independent w ∂τ) = ∫ w, G.independent w ∂τ :=
    integral_congr_ae (hr.mono (fun w hw => h.independent w hw))
  simp only [rankedSourceEvaluation,ho,hf,hs,hc,hj,hi,ω,τ] at *

end SKUpper.Marked
