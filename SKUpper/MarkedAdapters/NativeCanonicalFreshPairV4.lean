module
public import SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
public import SKUpper.MarkedAdapters.NativeCanonicalStructuralPairV4
import all SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
import all SKUpper.Marked.GenealogyObservations
import SKUpper.Joint.MarkedAddresses
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper

set_option maxHeartbeats 1300000

namespace SKUpper.Marked

open SourceConstruction
open scoped Classical
open private keptDescendant from SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
open private measurable_nativeObservation nativeObservation from SKUpper.Marked.GenealogyObservations

private theorem measurable_observedFeatureMean {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (r : Level) (t : Fin l) (F : Configuration m → ℝ) :
    Measurable (fun z : ObservedTreeSample m k l => sourceConditionalMean R z.1 r (z.2.2 t) F) := by
  let κ := rowTerminalFromV3 R r
  let _ : IsMarkovKernel κ := rowTerminalFromV3_markov R hR r
  have hm : Measurable (fun y : RowEntrance m => ∫ σ, F σ ∂κ y) :=
    ((measurable_of_finite F).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hfield : Measurable (fun z : ObservedTreeSample m k l => z.2.2 t) :=
    (measurable_pi_apply t).comp measurable_snd.snd
  have harg : Measurable (fun z : ObservedTreeSample m k l => (z.1,z.2.2 t)) :=
    measurable_fst.prodMk hfield
  simp_rw [sourceConditionalMean_eq_terminalV4 R hR]
  exact hm.comp harg

theorem freshPairConditionalPayoff_resolutionV4 (D : Trial) {k : ℕ}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (H : HistoryTree k)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (S : PhysicalAddressResolutionV4 H (![a,b])) (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    freshPairConditionalPayoffV4 D R S.after (S.keep.point a) (S.keep.point b) P F =
      freshPairConditionalPayoffV4 D R H a b P F := by
  let N := (D.N-1)+2
  let J := S.after
  let K := S.keep
  obtain ⟨i,hi⟩ := (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction
    N k R hR H a ha).1
  obtain ⟨j,hj⟩ := (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction
    N k R hR H b hb).1
  have hi' := keptDescendant K a ha i hi
  have hj' := keptDescendant K b hb j hj
  change onAncestry J.skeleton (K.point a).1 (J.skeleton.terminal (S.keep.spin i)) at hi'
  change onAncestry J.skeleton (K.point b).1 (J.skeleton.terminal (S.keep.spin j)) at hj'
  rw [S.spin i] at hi'
  rw [S.spin j] at hj'
  let path : Fin 2 → Fin k := ![i,j]
  let mark : Fin 2 → Level := ![a.2,b.2]
  let f (z : ObservedTreeSample N k 2) := P z.2.1 *
    (sourceConditionalMean R z.1 a.2 (z.2.2 0) F * sourceConditionalMean R z.1 b.2 (z.2.2 1) F)
  have hp : Measurable (fun z : ObservedTreeSample N k 2 => P z.2.1) :=
    (measurable_of_finite P).comp measurable_snd.fst
  have hf : Measurable f := hp.mul
    ((measurable_observedFeatureMean (m := N) (k := k) R hR a.2 (0 : Fin 2) F).mul
      (measurable_observedFeatureMean (m := N) (k := k) R hR b.2 (1 : Fin 2) F))
  have hMap (G : OriginalTree k) :
      (∫ z, f (nativeObservation R G path mark z) ∂rawLaw R G.level G.tree) =
        ∫ z, f z ∂observedTreeLaw R G path mark :=
    (integral_map (measurable_nativeObservation R G path mark).aemeasurable hf.aestronglyMeasurable).symm
  unfold freshPairConditionalPayoffV4
  calc
    _ = ∫ z, f (nativeObservation R J.original path mark z) ∂rawLaw R J.original.level J.original.tree := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R J _ (K.legality a ha) i hi' z,
        sourceAddressField_eq_descendingV4 R J _ (K.legality b hb) j hj' z,
        K.same_time a ha, K.same_time b hb]
      rfl
    _ = ∫ z, f z ∂observedTreeLaw R J.original path mark := hMap J.original
    _ = ∫ z, f z ∂observedTreeLaw R H.original path mark := by rw [S.observations R hR path mark]
    _ = ∫ z, f (nativeObservation R H.original path mark z) ∂rawLaw R H.original.level H.original.tree :=
      (hMap H.original).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R H a ha i hi z, sourceAddressField_eq_descendingV4 R H b hb j hj z]
      rfl

theorem nativeFreshPair_conditionalV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (a b : TreeAddress H.vertices)
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b) (A : AddressedAppend H)
    {u v : Fin (A.after.vertices+1)} (locA : Located A a u) (locB : Located A b v)
    (first : FreshExit A u A.first) (second : FreshExit A v A.second) (distinct : DistinctExitFields A u v)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R A.after.original (nativePairPayoffV4 D A P F) =
      freshPairConditionalPayoffV4 D R H a b P F := by
  let S := twoAddressResolutionV4 H a b ha hb
  let J := S.after
  let c := S.vertex 0
  let d := S.vertex 1
  let B := StructuralGraft.separate J c d
  have ha' : S.keep.point a = (c,J.skeleton.level c) := S.location 0
  have hb' : S.keep.point b = (d,J.skeleton.level d) := S.location 1
  obtain ⟨x,y,loc₁,loc₂,fresh₁,fresh₂,dist,_,_⟩ := StructuralGraft.separate_geometry J c d
  let C : AddressedAppend H := {
    arity := B.arity
    after := B.after
    keep := composeKeep S.keep B.keep
    first := B.first
    second := B.second
    distinct := B.distinct
    exhaustive := by
      intro e
      rcases B.exhaustive e with ⟨i,hi⟩ | hi | hi
      · exact Or.inl ⟨i, by change B.keep.spin (S.keep.spin i) = _; rw [S.spin i]; exact hi⟩
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi) }
  have liftFresh {z : Fin (B.after.vertices+1)} {l : Fin B.arity} (h : FreshExit B z l) :
      FreshExit C z l := by
    refine ⟨fun i => h.1 (S.keep.spin i),?_⟩
    change if B.after.skeleton.level z = 1 then _ else _
    by_cases hz : B.after.skeleton.level z = 1
    · simpa only [hz, ite_eq_left] using h.2
    · have e : B.after.skeleton.terminal l ≠ 0 ∧
          B.after.skeleton.parent (B.after.skeleton.terminal l) = z ∧
          OutsideOld B (B.after.skeleton.terminal l) := by simpa only [hz, if_false] using h.2
      rw [ite_eq_right hz]
      exact ⟨e.1,e.2.1,fun p hp => e.2.2 (S.keep.point p) (S.keep.legality p hp)⟩
  have hca : Located C a x := by
    change B.keep.point (S.keep.point a) = _
    rw [ha']
    exact loc₁
  have hcb : Located C b y := by
    change B.keep.point (S.keep.point b) = _
    rw [hb']
    exact loc₂
  have hPay : nativePairPayoffV4 D C P F = nativePairPayoffV4 D B P F := by
    funext σ
    have hs : σ ∘ C.keep.spin = σ ∘ B.keep.spin := by
      funext i
      change σ (B.keep.spin (S.keep.spin i)) = σ (B.keep.spin i)
      rw [S.spin i]
    simp only [nativePairPayoffV4, hs]
    rfl
  rw [nativeFreshPairPayoff_eq_of_contactsV4 D R hR a b ha hb A C locA locB first second distinct
    hca hcb (liftFresh fresh₁) (liftFresh fresh₂) dist P F, hPay]
  exact (structuralFreshPair_conditionalV4 D R hR J c d P F).trans (by
    rw [← ha', ← hb']
    exact freshPairConditionalPayoff_resolutionV4 D R hR H a b ha hb S P F)

end SKUpper.Marked
