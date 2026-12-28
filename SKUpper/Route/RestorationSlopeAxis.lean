module
public import SKUpper.Route.RestorationSlopeEvaluation
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Route.FreshReuseTailSections
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.SplitIndependentRankKernel
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Topology ContDiff

namespace SKUpper.Route.RestorationSlope

open Marked.NativeSchedule

open private splitSourceJet_nil_boundedAxis withinTests ActiveBoundedAxisV3.integral
  ActiveBoundedAxisV3.comp ActiveBoundedAxisV3.withinMoveIntegral
  ActiveBoundedAxisV3.add ActiveBoundedAxisV3.weight ActiveBoundedAxisV3.contDiffOn
  from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq
  from SKUpper.Route.FreshReuseTailSections
open private SKUpper.Route.rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private SKUpper.Route.spinAbs restoredDefect_abs_le from SKUpper.Route.SplitIndependentRankKernel
open PrivateForkGeometry (withinMoveRankedIntegrableV6_of_bounded_sections)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def BoundedFactor {D : Trial} (B : ℝ) (X : SplitRawTreeTest D) : Prop :=
  0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B

private theorem insert_bounded {D : Trial} (hN : 2 ≤ D.N) {B : ℝ} (hB : 1 ≤ B)
    {X : SplitRawTreeTest D} (hb : BoundedFactor B X) (A : AddressedAppend X.history)
    (c : Fin 2) (full : Bool) : BoundedFactor (2 * B) (X.insert A c full) := by
  refine ⟨Nat.zero_lt_of_lt A.first.isLt, ?_, ?_⟩
  · intro σ
    change |insertedTest A X.scalarTest (sourcePairTest D c (fun _ _ _ => 1)) σ| ≤ _
    simp only [insertedTest, sourcePairTest, sourceProbeFeature, mul_one, abs_mul, spinAbs]
    simpa only [mul_one] using (hb.2.1 (σ ∘ A.keep.spin)).trans (by linarith : B ≤ 2 * B)
  · intro σ
    change |insertedTest A X.restTest (restoredDefect D full) σ| ≤ _
    rw [insertedTest,abs_mul,mul_comm (2 : ℝ)]
    exact mul_le_mul (hb.2.2 (σ ∘ A.keep.spin)) (restoredDefect_abs_le hN full _ _ _)
      (abs_nonneg _) (by linarith)

private theorem independent_bounded {D : Trial} (hN : 2 ≤ D.N)
    (H : HistoryTree 2) (c : Fin 2) (full : Bool) :
    BoundedFactor 2 (splitIndependentRawTest D H c full) := by
  refine ⟨by change 0 < (2 : ℕ); decide, ?_, ?_⟩
  · intro σ
    simp [splitIndependentRawTest,rawIndependentTest,sourcePairTest,sourceProbeFeature,abs_mul]
  · intro σ
    exact restoredDefect_abs_le hN full _ _ _

private def fixedTest {D : Trial} (X : SplitRawTreeTest D) : SplitTestOn D (FreshReuseTailSections.fixedFamily X.history) :=
  ⟨fun p => X.scalarTest p.2,fun p => X.restTest p.2,
    (measurable_of_finite X.scalarTest).comp measurable_snd,
    (measurable_of_finite X.restTest).comp measurable_snd⟩

private theorem fixedTest_eq {D : Trial} (X : SplitRawTreeTest D) : (fixedTest X).test () = X := by
  cases X
  simp only [SplitTestOn.test,fixedTest]
  congr 1
  exact FreshReuseTailSections.fixedFamily_eq _

private def sourceOnTest {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : Marked.NativeSchedule.HistoryFamily I k} (A : SourceChoices D) (_ : SplitTestOn D F) (x : I) :
    AddressedSource D (F.history x) := Marked.NativeSchedule.sourceAt A F x

private theorem sourceOnTest_geometry {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : Marked.NativeSchedule.HistoryFamily I k} (A : SourceChoices D) (g : AllGeometry A) (Q : SplitTestOn D F) (x : I) :
    CanonicalAppendGeometry (sourceOnTest A Q x) := Marked.NativeSchedule.sourceAt_geometry A g F x

private theorem withinValueSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (choices : SourceChoices D) (X : SplitRawTreeTest D)
    (color : Fin 2) (full : Bool) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ v, |insertedValue choices (fixedTest X) color full t () v| ≤ B) :
    RankedSourceIntegrable D ((FreshReuseTailSections.fixedFamily X.history).history ()).skeleton
      (withinTests (insertedValue choices (fixedTest X) color full t ())) := by
  let F := FreshReuseTailSections.fixedFamily X.history
  let f := insertedValue choices (fixedTest X) color full t ()
  have slots (s : MoveSlot F.ref.vertices X.arity) : Measurable (fun w => f (s.sample w)) := by
    have hi : Measurable (fun w : ℝ × ℝ => ((),w)) := measurable_const.prodMk measurable_id
    exact (insertedValue_slot_measurable choices (fixedTest X) dom color full t s).comp hi
  exact withinMoveRankedIntegrableV6_of_bounded_sections (F.history ()) hB bound
    (rankedSections_of_borel (F.history ()) f (fusionUnitMoveMeasurable_of_slotMeasurable (F.history ()) f slots))

private theorem connected_boundedAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {Θ : Type} (X : Θ → SplitRawTreeTest D) {kmax : ℕ} (arity : ∀ z, (X z).arity ≤ kmax)
    {B : ℝ} (hB : 1 ≤ B) (bounded : ∀ z, BoundedFactor B (X z))
    (color : Fin 2) (full : Bool) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 1 F ∧ ∀ t z,
      F 0 t z = withinMoveIntegral (D := D) (X z).history (fun v =>
        ((X z).insert (v.apply (A (X z).arity (X z).history)) color full).value t) := by
  let Y (z : Θ) := (fixedTest (X z)).test ()
  let H (z : Θ) := (Y z).history
  let C (z : Θ) : AddressedSource D (H z) :=
    sourceOnTest A (fixedTest (X z)) ()
  let Ω := (z : Θ) × WithinMove (H z).vertices (Y z).arity
  let factors (p : Ω) : List (SplitRawTreeTest D) :=
    [(Y p.1).insert (p.2.apply (C p.1)) color full]
  have hY (z : Θ) : BoundedFactor B (Y z) := bounded z
  have size (p : Ω) : ((factors p).map SplitRawTreeTest.arity).sum ≤ kmax + 2 := by
    simp only [factors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (Marked.addressedAppend_arity_bounds (p.2.apply (C p.1))).2.trans
      (Nat.add_le_add_right (arity p.1) 2)
  have test (p : Ω) (Z : SplitRawTreeTest D) (hz : Z ∈ factors p) : BoundedFactor (2*B) Z := by
    simp only [factors,List.mem_singleton] at hz
    subst Z
    exact insert_bounded dom.2.1 hB (hY p.1) _ color full
  obtain ⟨L,hL,hLe⟩ := splitSourceJet_nil_boundedAxis jets Marked.rawNormalizationV4 dom realized
    (n := 1) (L := kmax + 2) (by decide) (B := 2*B) (by linarith) factors size test
  have hzero (t : ℝ) (p : Ω) : L 0 t p = insertedValue A (fixedTest (X p.1)) color full t () p.2 := by
    simpa only [factors, splitSourceJet,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      insertedValue,Y,C,sourceOnTest] using hLe t p full
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Θ) :
      RankedSourceIntegrable D (H z).skeleton (withinTests fun v => L 0 t ⟨z,v⟩) := by
    obtain ⟨M,hM,hBound⟩ := hL.1 0 (by decide)
    simp_rw [hzero]
    exact withinValueSections dom A (X z) color full t hM (fun v => by
      rw [← hzero t ⟨z,v⟩]
      exact hBound t ht ⟨z,v⟩)
  have hW := hL.withinMoveIntegral (D := D) (L := kmax) (F := fun i t z v => L i t ⟨z,v⟩)
    H (fun z => (bounded z).1) arity hS
  refine ⟨_,hW,fun t z => ?_⟩
  simp_rw [hzero]
  have he := withinInsert_eq_of_source dom (Y z) (hY z).1 (C z) (A (Y z).arity (Y z).history)
    (sourceOnTest_geometry A g (fixedTest (X z)) ()) (g _ _) color full t
  exact he.trans (congrArg (fun Q : SplitRawTreeTest D =>
    withinMoveIntegral (D := D) Q.history (fun w =>
      (Q.insert (w.apply (A Q.arity Q.history)) color full).value t)) (fixedTest_eq (X z)))

private theorem independent_boundedAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {Θ : Type} (X : Θ → SplitRawTreeTest D) {kmax : ℕ} (arity : ∀ z, (X z).arity ≤ kmax)
    {B : ℝ} (hB : 1 ≤ B) (bounded : ∀ z, BoundedFactor B (X z))
    (color : Fin 2) (full : Bool) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 1 F ∧ ∀ t z,
      F 0 t z = (X z).value t *
        ∫ w, (splitIndependentRawTest D ((A (X z).arity (X z).history).independent w) color full).value t
          ∂freeRanks D.s := by
  let newPair (z : Θ) (w : ℝ) :=
    splitIndependentRawTest D ((A (X z).arity (X z).history).independent w) color full
  let factors (p : Θ × ℝ) : List (SplitRawTreeTest D) := [X p.1,newPair p.1 p.2]
  have size (p : Θ × ℝ) : ((factors p).map SplitRawTreeTest.arity).sum ≤ kmax + 2 := by
    simpa only [factors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,newPair,
      splitIndependentRawTest] using Nat.add_le_add_right (arity p.1) 2
  have enlarge {L U : ℝ} (h : L ≤ U) {Z : SplitRawTreeTest D} (hZ : BoundedFactor L Z) :
      BoundedFactor U Z :=
    ⟨hZ.1,fun σ => (hZ.2.1 σ).trans h,fun σ => (hZ.2.2 σ).trans h⟩
  have test (p : Θ × ℝ) (Z : SplitRawTreeTest D) (hz : Z ∈ factors p) : BoundedFactor (2*B) Z := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact enlarge (by linarith) (bounded p.1)
    · exact enlarge (by linarith) (independent_bounded dom.2.1 _ color full)
  obtain ⟨L,hL,hLe⟩ := splitSourceJet_nil_boundedAxis jets Marked.rawNormalizationV4 dom realized
    (n := 1) (L := kmax + 2) (by decide) (B := 2*B) (by linarith) factors size test
  have hzero (t : ℝ) (z : Θ) (w : ℝ) : L 0 t (z,w) = (X z).value t * (newPair z w).value t := by
    simpa only [factors, splitSourceJet,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      using hLe t (z,w) full
  let _ := Marked.freeRanks_finite D
  have hS (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (z : Θ) :
      AEStronglyMeasurable (fun w => L 0 t (z,w)) (freeRanks D.s) := by
    simp_rw [hzero]
    exact ((splitIndependent_integrable_on_source dom (A (X z).arity (X z).history)
      (g _ _) color full t).1.const_mul ((X z).value t)).aestronglyMeasurable
  have hI := hL.integral (F := fun i t z w => L i t (z,w)) (fun _ => freeRanks D.s)
    (fun _ => inferInstance) ⟨1,by norm_num,fun _ => Marked.freeRanks_real_univ_le D⟩ hS
  refine ⟨_,hI,fun t z => ?_⟩
  simp_rw [hzero]
  rw [integral_const_mul]

theorem evaluate_boundedAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {Θ : Type} (X : Θ → SplitRawTreeTest D) {kmax : ℕ} (arity : ∀ z, (X z).arity ≤ kmax)
    {B : ℝ} (hB : 1 ≤ B) (bounded : ∀ z, BoundedFactor B (X z))
    (color : Fin 2) (full : Bool) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 1 F ∧ ∀ t z,
      F 0 t z = evaluate (X z) (A (X z).arity (X z).history) color full t := by
  obtain ⟨L,hL,hLe⟩ := connected_boundedAxis dom jets realized g X arity hB bounded color full
  obtain ⟨R,hR,hRe⟩ := independent_boundedAxis dom jets realized g X arity hB bounded color full
  have hRw := hR.weight (fun _ => D.s) ⟨|D.s|,abs_nonneg _,fun _ => le_rfl⟩
  refine ⟨_,hL.add hRw,fun t z => ?_⟩
  simp only [evaluate,hLe,hRe]

end SKUpper.Route.RestorationSlope
