module
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
public import SKUpper.Route.Marked.SourceHeatHandoff
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Classical

namespace SKUpper.Route
set_option backward.isDefEq.respectTransparency false

open private ScalarOnly RestOnly SplitRawTreeTest.joined SplitRawTreeTest.separated
  splitSourceProduct_eq singleForkAppends_nonempty protectedAppends_nonempty
  singleForkProbe protectedProbe protectedClipTest probeProduct_scalar protectedClip_rest
  InactiveProbe.splitValues_of_normalization from
  SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
open private sourceAxis_face_one sourceJet_face_hasDerivWithinAt
  contDiffOn_succ_of_hasDerivWithinAt from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

private theorem sourceJet_face_contDiffOn_one
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A)
    {factors : List (RawTreeTest D)} (positive : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (bound : moves.length ≤ 3) :
    ContDiffOn ℝ 1 (fun x => sourceJet A (sourceFace 0 x) moves factors) (Icc 0 1) := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => sourceJet A (sourceFace 0 t) moves factors)
      (sourceJet A (sourceFace 0 x) (moves ++ [1]) factors) (Icc 0 1) x :=
    fun x hx => sourceJet_face_hasDerivWithinAt jets domain realized positive (by omega) hx
  have hcont : ContinuousOn (fun x => sourceJet A (sourceFace 0 x) (moves ++ [1]) factors)
      (Icc 0 1) := by
    have h := (jets D K trial domain A realized factors positive moves (sourceFace 0 0) 1
      (by omega)).1
    exact h.congr (fun x _ => by simp only [sourceAxis_face_one])
  have hreg : ContDiffOn ℝ ((0 : ℕ) : ℕ∞ω)
      (fun x => sourceJet A (sourceFace 0 x) (moves ++ [1]) factors) (Icc 0 1) :=
    contDiffOn_zero.2 hcont
  have h := contDiffOn_succ_of_hasDerivWithinAt hderiv hreg
  simpa using h

private theorem pureSplit_eq_joined {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (A : SourceChoices D) (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (xs : List (SplitRawTreeTest D))
    (hs : ∀ Y ∈ xs, SplitRawTreeTest.separated Y) :
    sourceJet A (sourceFace 0 x) (List.replicate n 0) (xs.map SplitRawTreeTest.joined) =
      splitSourceJet A x false (List.replicate n 0) xs := by
  induction n generalizing xs with
  | zero =>
    simp only [List.replicate_zero, sourceJet, splitSourceJet, List.map_map, Function.comp_def]
    apply congrArg List.prod
    exact List.map_congr_left fun X hX =>
      InactiveProbe.splitValues_of_normalization Marked.rawNormalizationV4 D K trial dom x hx X (hs X hX)
  | succ n ih =>
    simp only [List.replicate_succ, sourceJet, splitSourceJet]
    exact congrArg (incidentVariance D / 2 * ·) (splitSourceProduct_eq A xs hs _ _ (fun ys hys => ih ys hys))

private theorem pureSplit_smooth {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (ha : RealizedSourceChoices D A)
    (xs : List (SplitRawTreeTest D)) (positive : ∀ Y ∈ xs, 0 < Y.arity)
    (hs : ∀ Y ∈ xs, SplitRawTreeTest.separated Y) :
    ContDiffOn ℝ 1 (fun x => splitSourceJet A x false [0,0,0] xs) (Icc 0 1) := by
  have hp : ∀ Y ∈ xs.map SplitRawTreeTest.joined, 0 < Y.arity := by
    intro Y h
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp h
    exact positive X hX
  exact (sourceJet_face_contDiffOn_one MarkedHeat.repeatedSourceJet dom ha hp [0,0,0] (by decide)).congr
    fun x hx => (pureSplit_eq_joined dom A 3 x hx xs hs).symm

theorem pureCubicAxis {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (tag : MarkedTest) (p q : Level)
    (original : activeOriginalDomain D tag p q) :
    ContDiffOn ℝ 1 (fun x => activeSplitCorner D tag p q [0,0,0] x false) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := MarkedHeat.oldAndFreshAttachments.2 D K trial dom
  have hc : Nonempty (realizedChoices D) := ⟨⟨B,hB⟩⟩
  let A := (Classical.choice hc).val
  have hA : RealizedSourceChoices D A := (Classical.choice hc).property
  cases tag with
  | oneOriginal =>
    have he := singleForkAppends_nonempty hA MarkedHeat.oldAndFreshAttachments.1 p
    let H := (Classical.choice he).val.base
    let X : SplitRawTreeTest D := ⟨2,H,singleForkProbe D,fun _ => 1⟩
    have sep : SplitRawTreeTest.separated X := ⟨probeProduct_scalar D 0 1, fun _ _ _ => rfl⟩
    simp only [activeSplitCorner,chooseSourceValue,dite_eq_left hc,dite_eq_left he]
    change ContDiffOn ℝ 1 (fun x => splitSourceJet A x false [0,0,0] [X]) (Icc 0 1)
    exact pureSplit_smooth dom hA [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using sep)
  | protectedPair =>
    have he := protectedAppends_nonempty hA MarkedHeat.oldAndFreshAttachments.1 original.2.2
    let H := (Classical.choice he).val.base
    let X : SplitRawTreeTest D := ⟨4,H,protectedProbe D,protectedClipTest D q⟩
    let Y : SplitRawTreeTest D := ⟨4,H,protectedProbe D,fun _ => 1⟩
    let Z : SplitRawTreeTest D := ⟨4,H,fun _ => 1,protectedClipTest D q⟩
    have hp : ScalarOnly (protectedProbe D) := probeProduct_scalar D 0 1
    have sx : SplitRawTreeTest.separated X := ⟨hp,protectedClip_rest D q⟩
    have sy : SplitRawTreeTest.separated Y := ⟨hp,fun _ _ _ => rfl⟩
    have sz : SplitRawTreeTest.separated Z := ⟨fun _ _ _ => rfl,protectedClip_rest D q⟩
    have a := pureSplit_smooth dom hA [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using sx)
    have b := pureSplit_smooth dom hA [Y,Z] (by simp [Y,Z]) (by simpa only [List.forall_mem_singleton, List.forall_mem_cons, List.forall_mem_nil, and_true] using (And.intro sy sz))
    simp only [activeSplitCorner,chooseSourceValue,dite_eq_left hc,dite_eq_left he]
    change ContDiffOn ℝ 1 (fun x => splitSourceJet A x false [0,0,0] [X] - splitSourceJet A x false [0,0,0] [Y,Z]) (Icc 0 1)
    exact a.sub b

def MixedCubicAxisV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ContDiffOn ℝ 1 (fun x => activeSplitCorner D tag p q [0,1,1] x false) (Icc 0 1)

theorem cubicAxes_of_mixed (mixed : MixedCubicAxisV1Statement) : ActiveCubicSplitAxesSmoothV3Statement :=
  fun D K tr dom tag p q h => ⟨pureCubicAxis dom tag p q h,mixed D K tr dom tag p q h⟩

end SKUpper.Route
