module
public import SKUpper.MarkedAdapters.NativeIncidentRankPayoffsV5
public import SKUpper.Route.Marked.BoundedContactFubini
public import SKUpper.Route.Marked.ConditionalFeatureMaps
public import SKUpper.MarkedAdapters.NativeConditionalFeatureBorelV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativePaper FourPapersCommon
open scoped BigOperators Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked SKUpper.Marked.IncidentSpatial
open private choice_legalAddress from SKUpper.MarkedAdapters.RoundedRankLawV4
open private measurable_sourceAddressField from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
open private measurable_readTreeTest from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

def recordFeatureSlots (D : Trial) (R : CascadeRow ((D.N-1)+2)) (F : SourceSpin D → ℝ)
    {k : ℕ} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) : RankedSourceTests H.vertices k :=
  let f := fun l => F (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels l) z.2)
  let x := fun a => sourceAddressField R H a z
  rankedRecordSlotsV5 D H.skeleton f (fun a => sourceConditionalMean R z.1 a.2 (x a) F)
    (fun a r => sourceFutureSquare R z.1 a.2 r (x a) F)

theorem recordFeatureSlots_jointIntegrable (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (F : SourceSpin D → ℝ) (hF : ∀ s, ‖F s‖ ≤ 1) {k : ℕ} (H : HistoryTree k) (P : SourceTest D k)
    (μ : Measure (RowRecord ((D.N-1)+2) k H)) [IsFiniteMeasure μ] :
    JointRankIntegrableV5 μ D H.skeleton (fun z => scaleRankedV5 (readTreeTest D H.original P z.2)
      (recordFeatureSlots D R F H z)) := by
  let T := H.skeleton
  let f := fun (l : Fin k) (z : (RowRecord ((D.N-1)+2) k H)) => F (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels l) z.2)
  let W := fun (z : (RowRecord ((D.N-1)+2) k H)) => readTreeTest D H.original P z.2
  let A := choiceAddress D T
  let Q := freeQuantile D
  let x := fun p : (RowRecord ((D.N-1)+2) k H) × (AddressChoice H.vertices) => sourceAddressField R H (A p.2) p.1
  have hW : Measurable W := (measurable_readTreeTest D H.original P).comp
    (measurable_snd : Measurable (fun z : RowRecord ((D.N-1)+2) k H => z.2))
  obtain ⟨K,hK⟩ := (Set.finite_range fun σ => ‖P σ‖).bddAbove
  have hbound (z) : ‖W z‖ ≤ K := hK ⟨_,rfl⟩
  have hf (l) : Measurable (f l) := (Measurable.of_discrete : Measurable F).comp
    ((measurable_observationLeafSpin _ (H.original.labels l)).comp measurable_snd)
  have hA : Measurable A := measurable_choiceAddress D T
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hx : Measurable x := (measurable_sourceAddressField (R := R) (fun j => (hR.2.2.2 j).2.1.measurable) H).comp
    ((hA.comp measurable_snd).prodMk measurable_fst)
  let g : (RowRecord ((D.N-1)+2) k H) → Couplings ((D.N-1)+2) := Prod.fst
  have hg : Measurable g := measurable_fst
  let π : (RowRecord ((D.N-1)+2) k H) × ((AddressChoice H.vertices) × ℝ) → (RowRecord ((D.N-1)+2) k H) × (AddressChoice H.vertices) := fun p => (p.1,p.2.1)
  have hπ : Measurable π := measurable_fst.prodMk measurable_snd.fst
  have m₁ := SKUpper.Route.MarkedHeat.measurable_conditionalMean_at (α := (RowRecord ((D.N-1)+2) k H) × (AddressChoice H.vertices)) R hR F
    (g ∘ Prod.fst) ((Prod.snd ∘ A) ∘ Prod.snd) x
    (hg.comp measurable_fst) (hA.snd.comp measurable_snd) hx
  have m₂ := SKUpper.Route.MarkedHeat.measurable_futureSquare_at (α := (RowRecord ((D.N-1)+2) k H) × ((AddressChoice H.vertices) × ℝ)) R hR F
    (g ∘ Prod.fst) ((Prod.snd ∘ A) ∘ (Prod.fst ∘ Prod.snd)) (Q ∘ (Prod.snd ∘ Prod.snd)) (x ∘ π)
    (hg.comp measurable_fst) (hA.snd.comp measurable_snd.fst) (hQ.comp measurable_snd.snd) (hx.comp hπ)
  exact SKUpper.Route.MarkedHeat.boundedContactFubini μ D T W hW K hbound f hf (fun _ _ => hF _)
    (fun z a => sourceConditionalMean R z.1 a.2 (sourceAddressField R H a z) F)
    (fun z a r => sourceFutureSquare R z.1 a.2 r (sourceAddressField R H a z) F)
    m₁ (fun _ => norm_sourceConditionalMean_le_oneV4 R hR F hF _ _ _)
    m₂ (fun _ h => norm_sourceFutureSquare_le_oneV4 R hR F hF _ h.le _)

theorem recordFeatureSlots_legal (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (P : SourceTest D k) (F : SourceSpin D → ℝ)
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) :
    LegalRankAgreementV5 D H.skeleton (expectRankedV5 (rawLaw R H.original.level H.original.tree)
        (fun z => scaleRankedV5 (readTreeTest D H.original P z.2) (recordFeatureSlots D R F H z)))
      (graftSlotsV5 A (fun B => rowTestValue D R B.after.original (nativePairPayoffV4 D B P F)) (fun _ => 0)) := by
  let a := choiceAddress D H.skeleton
  constructor
  · intro l m ne
    change _ = if h : l ≠ m then rowTestValue D R (A.oldPair l m h).after.original (nativePairPayoffV4 D (A.oldPair l m h) P F) else 0
    rw [dite_eq_left ne]
    exact (oldPair_featureMomentV5 D hk A hA R hR P F ne).symm
  · intro l b hb
    obtain ⟨v,hv,ho,he,_,_⟩ := hA.2.1 l b hb
    have eq := oldFresh_conditionalV4 D R hR H (a b) (choice_legalAddress hb) l (A.oldFresh l b) hv ho he P F
    have hP : oldFreshPairPayoffV4 D (A.oldFresh l b) P F = nativePairPayoffV4 D (A.oldFresh l b) P F := by
      funext σ
      exact mul_assoc _ _ _
    rw [hP] at eq
    refine Eq.trans ?_ eq.symm
    apply integral_congr_ae
    exact .of_forall fun z => (mul_assoc _ _ _).symm
  · intro b c hb hc
    obtain ⟨v,w,lv,lw,ev,ew,hs,_,_⟩ := hA.2.2.1 b c hb hc
    exact (nativeFreshPair_conditionalV4 D R hR H (a b) (a c) (choice_legalAddress hb)
      (choice_legalAddress hc) (A.separate b c) lv lw ev ew hs P F).symm
  · intro b hb
    obtain ⟨v,lv,ev,ew,hs,_,_⟩ := hA.2.2.2.1 b hb
    have eq := nativeFreshPair_conditionalV4 D R hR H (a b) (a b) (choice_legalAddress hb)
      (choice_legalAddress hb) (A.same b) lv lv ev ew hs P F
    refine Eq.trans ?_ eq.symm
    apply integral_congr_ae
    exact .of_forall fun z => congrArg (_ * ·) (pow_two _)
  · intro b w hb hw ht
    obtain ⟨v,z,lv,outside,time,_,parent,e₁,e₂,dist,_,_⟩ := hA.2.2.2.2.1 b w hb hw ht
    exact (nativeFuturePair_conditionalV4 D R hR H hk (a b) (choice_legalAddress hb)
      (freeQuantile D w) ht (A.branch b w) lv outside time parent e₁ e₂ dist P F).symm
  · intro w _
    change (∫ z, readTreeTest D H.original P z.2 * 0 ∂rawLaw R H.original.level H.original.tree) = 0
    simp

end SKUpper.Route.MarkedHeat
