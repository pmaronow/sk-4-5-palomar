module
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
public import SKUpper.Route.Marked.SourceHeatHandoff
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff

namespace SKUpper.Route.MarkedHeat

open private RankedSlot RankedSourceTests.read splitSourceJet_nil_boundedAxis abs_rawProtectedTest_rest
  ActiveBoundedAxisV3.rankedSourceEvaluation ActiveBoundedAxisV3.zero ActiveBoundedAxisV3.add
  ActiveBoundedAxisV3.getD ActiveBoundedAxisV3.comp ActiveBoundedAxisV3.weight
  ActiveBoundedAxisV3.contDiffOn from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 128
set_option backward.isDefEq.respectTransparency false

inductive MixedCubicReach {D : Trial} (A : SourceChoices D) (start : List (SplitRawTreeTest D)) :
    List (Fin 2) → List (SplitRawTreeTest D) → Prop
  | root : MixedCubicReach A start [0, 1, 1] start
  | ofWithin {c moves pre X post} (h : MixedCubicReach A start (c :: moves) (pre ++ X :: post))
      (w : WithinMove X.history.vertices X.arity) :
      MixedCubicReach A start moves (pre ++ X.insert (w.apply (A X.arity X.history)) c false :: post)
  | ofIndependent {c moves pre X post} (h : MixedCubicReach A start (c :: moves) (pre ++ X :: post))
      (w : ℝ) :
      MixedCubicReach A start moves
        (pre ++ X :: splitIndependentRawTest D ((A X.arity X.history).independent w) c false :: post)

def MixedCubicRankSections {D : Trial} (A : SourceChoices D) (start : List (SplitRawTreeTest D)) : Prop :=
  ∀ (c : Fin 2) moves pre (X : SplitRawTreeTest D) post,
    MixedCubicReach A start (c :: moves) (pre ++ X :: post) →
    ∀ t ∈ Icc (0 : ℝ) 1,
      RankedSourceIntegrable D X.history.skeleton
        (activeSplitTestsV3 X (A X.arity X.history) c false
          (fun ys => splitSourceJet A t false moves (pre ++ ys ++ post)))

private def FactorBound {D : Trial} (B : ℝ) (X : SplitRawTreeTest D) : Prop :=
  0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B

private theorem FactorBound.mono {D : Trial} {B C : ℝ} {X : SplitRawTreeTest D}
    (h : FactorBound B X) (hBC : B ≤ C) : FactorBound C X :=
  ⟨h.1, fun σ => (h.2.1 σ).trans hBC, fun σ => (h.2.2 σ).trans hBC⟩

private theorem abs_probeFeature (D : Trial) (c : Fin 2) (σ : SourceSpin D) :
    |sourceProbeFeature D c σ| = 1 := by
  unfold sourceProbeFeature
  cases σ (probeSite D c) <;> norm_num [Paper.spinSign]

private theorem abs_restoredDefect_false (D : Trial) (q : Level) (σ τ : SourceSpin D) :
    |restoredDefect D false q σ τ| ≤ 2 := by
  obtain ⟨h₀, h₁⟩ := Marked.extendedMean_mem_unit D q
  have h := Marked.comparison_abs_overlap_le
    (fun i : Fin (D.N - 1) => σ ⟨i.val, by omega⟩)
    (fun i : Fin (D.N - 1) => τ ⟨i.val, by omega⟩)
  change |sourceRestOverlap D σ τ| ≤ 1 at h
  change |sourceRestOverlap D σ τ - extendedMean D q| ≤ 2
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h₀]; linarith)

private theorem inserted_bound {D : Trial} {B : ℝ} (hB : 1 ≤ B)
    {X : SplitRawTreeTest D} (hX : FactorBound B X) (P : AddressedAppend X.history) (c : Fin 2) :
    FactorBound (2 * B) (X.insert P c false) := by
  refine ⟨Nat.zero_lt_of_lt P.first.isLt, ?_, ?_⟩
  · intro σ
    change |insertedTest P X.scalarTest (sourcePairTest D c (fun _ _ _ => 1)) σ| ≤ _
    simp only [insertedTest, sourcePairTest, mul_one, abs_mul, abs_probeFeature]
    simpa only [mul_one] using (hX.2.1 (σ ∘ P.keep.spin)).trans (by linarith : B ≤ 2 * B)
  · intro σ
    change |insertedTest P X.restTest (restoredDefect D false) σ| ≤ _
    unfold insertedTest
    rw [abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul (hX.2.2 (σ ∘ P.keep.spin)) (abs_restoredDefect_false D _ _ _)
      (abs_nonneg _) (by linarith)

private theorem independent_bound {D : Trial} (G : HistoryTree 2) (c : Fin 2) :
    FactorBound 2 (splitIndependentRawTest D G c false) := by
  refine ⟨by change 0 < 2; decide, ?_, ?_⟩
  · intro σ
    simp [splitIndependentRawTest, rawIndependentTest, sourcePairTest, abs_mul, abs_probeFeature]
  · intro σ
    exact abs_restoredDefect_false D _ _ _

private theorem reachable_bounds {D : Trial} {A : SourceChoices D} {start xs : List (SplitRawTreeTest D)}
    {moves : List (Fin 2)} (h : MixedCubicReach A start moves xs)
    {L : ℕ} {B : ℝ} (hB : 1 ≤ B) (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ X ∈ start, FactorBound B X) :
    moves.length ≤ 3 ∧ (xs.map SplitRawTreeTest.arity).sum + 2 * moves.length ≤ L + 6 ∧
      ∀ X ∈ xs, FactorBound (B * 2 ^ (3 - moves.length)) X := by
  induction h with
  | root =>
      refine ⟨by decide, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]; omega
      · simpa using tests
  | @ofWithin c moves pre X post h w ih =>
      let P := w.apply (A X.arity X.history)
      let b := B * 2 ^ (3 - (c :: moves).length)
      obtain ⟨hl, hs, ht⟩ := ih
      have hb : 1 ≤ b := by
        unfold b
        exact one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
      have hstep : B * 2 ^ (3 - moves.length) = 2 * b := by
        have he : 3 - moves.length = 3 - (c :: moves).length + 1 := by
          simp only [List.length_cons] at hl ⊢; omega
        rw [he, pow_succ]; unfold b; ring
      have harity := (Marked.addressedAppend_arity_bounds P).2
      refine ⟨by simpa only [List.length_cons] using Nat.le_of_succ_le hl, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          List.length_cons, SplitRawTreeTest.insert] at hs ⊢
        change (w.apply (A X.arity X.history)).arity ≤ X.arity + 2 at harity
        omega
      · intro Y hY
        rw [hstep]
        simp only [List.mem_append, List.mem_cons] at hY
        rcases hY with hp | rfl | ht'
        · exact (ht Y (List.mem_append_left _ hp)).mono (by linarith)
        · exact inserted_bound hb (ht X (by simp)) P c
        · exact (ht Y (List.mem_append_right _ (List.mem_cons_of_mem _ ht'))).mono (by linarith)
  | @ofIndependent c moves pre X post h w ih =>
      let b := B * 2 ^ (3 - (c :: moves).length)
      obtain ⟨hl, hs, ht⟩ := ih
      have hb : 1 ≤ b := by
        unfold b
        exact one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
      have hstep : B * 2 ^ (3 - moves.length) = 2 * b := by
        have he : 3 - moves.length = 3 - (c :: moves).length + 1 := by
          simp only [List.length_cons] at hl ⊢; omega
        rw [he, pow_succ]; unfold b; ring
      refine ⟨by simpa only [List.length_cons] using Nat.le_of_succ_le hl, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          List.length_cons, splitIndependentRawTest] at hs ⊢
        omega
      · intro Y hY
        rw [hstep]
        simp only [List.mem_append, List.mem_cons] at hY
        rcases hY with hp | rfl | rfl | ht'
        · exact (ht Y (List.mem_append_left _ hp)).mono (by linarith)
        · exact (ht Y (by simp)).mono (by linarith)
        · exact (independent_bound ((A X.arity X.history).independent w) c).mono (by linarith)
        · exact (ht Y (List.mem_append_right _ (List.mem_cons_of_mem _ ht'))).mono (by linarith)

theorem mixedCubicReach_bounds {D : Trial} {A : SourceChoices D}
    {start xs : List (SplitRawTreeTest D)} {moves : List (Fin 2)}
    (h : MixedCubicReach A start moves xs) {L : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ X ∈ start, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B) :
    moves.length ≤ 3 ∧ (xs.map SplitRawTreeTest.arity).sum + 2 * moves.length ≤ L + 6 ∧
      ∀ X ∈ xs, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B * 2 ^ (3 - moves.length)) ∧
        ∀ σ, |X.restTest σ| ≤ B * 2 ^ (3 - moves.length) :=
  reachable_bounds h hB size tests

private abbrev Reached {D : Trial} (A : SourceChoices D) (start : List (SplitRawTreeTest D))
    (moves : List (Fin 2)) := {xs // MixedCubicReach A start moves xs}

private abbrev Context {D : Trial} (A : SourceChoices D) (start : List (SplitRawTreeTest D))
    (c : Fin 2) (moves : List (Fin 2)) :=
  {z : List (SplitRawTreeTest D) × SplitRawTreeTest D × List (SplitRawTreeTest D) //
    MixedCubicReach A start (c :: moves) (z.1 ++ z.2.1 :: z.2.2)}

private def contexts {D : Trial} {A : SourceChoices D} {start : List (SplitRawTreeTest D)}
    {c : Fin 2} {moves : List (Fin 2)} (pre : List (SplitRawTreeTest D)) :
    (xs : List (SplitRawTreeTest D)) → MixedCubicReach A start (c :: moves) (pre ++ xs) →
      List (Context A start c moves)
  | [], _ => []
  | X :: post, h =>
      ⟨(pre, X, post), h⟩ :: contexts (pre ++ [X]) post (by simpa [List.append_assoc] using h)

private theorem contexts_length {D : Trial} {A : SourceChoices D} {start : List (SplitRawTreeTest D)}
    {c : Fin 2} {moves : List (Fin 2)} (pre xs : List (SplitRawTreeTest D))
    (h : MixedCubicReach A start (c :: moves) (pre ++ xs)) : (contexts pre xs h).length = xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons X tail ih => simp [contexts, ih]

private theorem context_sum {D : Trial} {A : SourceChoices D} {start : List (SplitRawTreeTest D)}
    {c : Fin 2} {moves : List (Fin 2)} (pre xs : List (SplitRawTreeTest D))
    (h : MixedCubicReach A start (c :: moves) (pre ++ xs)) (F : List (SplitRawTreeTest D) → ℝ) :
    ((contexts pre xs h).map (fun z =>
      let X := z.val.2.1
      splitEvaluationFor X (A X.arity X.history) c false
        (fun ys => F (z.val.1 ++ ys ++ z.val.2.2)))).sum =
      splitSourceProduct A c false (fun ys => F (pre ++ ys)) xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons X tail ih =>
      simp only [contexts, List.map_cons, List.sum_cons, splitSourceProduct]
      rw [ih]
      simp only [List.append_assoc, List.singleton_append]

private theorem boundedAxis_listSum {Θ Ω : Type*} {F : ℕ → ℝ → Θ → ℝ}
    (hF : ActiveBoundedAxisV3 1 F) {L : ℕ} (rows : Ω → List Θ) (hL : ∀ z, (rows z).length ≤ L) :
    ActiveBoundedAxisV3 1 (fun i t z => ((rows z).map (F i t)).sum) := by
  induction L generalizing rows with
  | zero =>
      have hnil (z : Ω) : rows z = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hL z))
      simpa only [hnil, List.map_nil, List.sum_nil] using (ActiveBoundedAxisV3.zero 1 (Ω := Ω))
  | succ L ih =>
      have htail z : (rows z).tail.length ≤ L := by rw [List.length_tail]; have := hL z; omega
      have hs (i : ℕ) (t : ℝ) (z : Ω) : ((rows z).map (F i t)).sum =
          (((rows z).head?).map (F i t)).getD 0 + (((rows z).tail).map (F i t)).sum := by
        cases rows z <;> simp
      simp only [hs]
      exact (hF.getD (fun z => (rows z).head?)).add (ih (fun z => (rows z).tail) htail)

private def revisedContext {D : Trial} {A : SourceChoices D} {start : List (SplitRawTreeTest D)}
    {c : Fin 2} {moves : List (Fin 2)} (z : Context A start c moves)
    (s : RankedSlot z.val.2.1.history.vertices z.val.2.1.arity) : Option (Reached A start moves) :=
  match s with
  | .oldPair i j => if h : i ≠ j then some ⟨_, z.property.ofWithin (.oldPair i j h)⟩ else none
  | .oldFresh i w => some ⟨_, z.property.ofWithin (.oldFresh i w)⟩
  | .separate v w => some ⟨_, z.property.ofWithin (.separate v w)⟩
  | .same w => some ⟨_, z.property.ofWithin (.same w)⟩
  | .branch v w => some ⟨_, z.property.ofWithin (.branch v w)⟩
  | .independent w => some ⟨_, z.property.ofIndependent w⟩

private theorem rankedTests_ext {v k : ℕ} (F G : RankedSourceTests v k)
    (h : ∀ slot, F.read slot = G.read slot) : F = G := by
  have h₁ : F.oldPair = G.oldPair := funext fun a => funext fun b => h (.oldPair a b)
  have h₂ : F.oldFresh = G.oldFresh := funext fun i => funext fun w => h (.oldFresh i w)
  have h₃ : F.separate = G.separate := funext fun v => funext fun w => h (.separate v w)
  have h₄ : F.same = G.same := funext fun w => h (.same w)
  have h₅ : F.branch = G.branch := funext fun v => funext fun w => h (.branch v w)
  have h₆ : F.independent = G.independent := funext fun w => h (.independent w)
  cases F
  cases G
  simp_all

private theorem step_boundedAxis {D : Trial} {A : SourceChoices D} {start : List (SplitRawTreeTest D)}
    (sections : MixedCubicRankSections A start) (c : Fin 2) (moves : List (Fin 2)) (L : ℕ)
    (size : ∀ (xs : Reached A start (c :: moves)), (xs.val.map SplitRawTreeTest.arity).sum ≤ L)
    (positive : ∀ (xs : Reached A start (c :: moves)), ∀ X ∈ xs.val, 0 < X.arity)
    {F : ℕ → ℝ → Reached A start moves → ℝ} (hF : ActiveBoundedAxisV3 1 F)
    (hzero : ∀ t z, F 0 t z = splitSourceJet A t false moves z.val) :
    ∃ G : ℕ → ℝ → Reached A start (c :: moves) → ℝ, ActiveBoundedAxisV3 1 G ∧
      ∀ t z, G 0 t z = splitSourceJet A t false (c :: moves) z.val := by
  classical
  let Θ := Context A start c moves
  let R (i : ℕ) (t : ℝ) (z : Θ) : RankedSourceTests z.val.2.1.history.vertices z.val.2.1.arity :=
    let value := fun s => ((revisedContext z s).map (F i t)).getD 0
    ⟨fun a b => value (.oldPair a b), fun i w => value (.oldFresh i w),
      fun v w => value (.separate v w), fun w => value (.same w),
      fun v w => value (.branch v w), fun w => value (.independent w)⟩
  have hRead (i : ℕ) (t : ℝ) (z : Θ) (s : RankedSlot z.val.2.1.history.vertices z.val.2.1.arity) :
      (R i t z).read s = ((revisedContext z s).map (F i t)).getD 0 := by
    cases s <;> rfl
  have hR (t : ℝ) (z : Θ) :
      R 0 t z = activeSplitTestsV3 z.val.2.1 (A z.val.2.1.arity z.val.2.1.history) c false
        (fun ys => splitSourceJet A t false moves (z.val.1 ++ ys ++ z.val.2.2)) := by
    apply rankedTests_ext
    intro s
    rw [hRead]
    cases s with
    | oldPair i j =>
        by_cases h : i = j <;>
          simp [revisedContext, RankedSourceTests.read, activeSplitTestsV3, h, hzero, WithinMove.apply]
    | oldFresh | separate | same | branch | independent =>
        simp [revisedContext, RankedSourceTests.read, activeSplitTestsV3, hzero, WithinMove.apply]
  have hm (z : Θ) : z.val.2.1 ∈ z.val.1 ++ z.val.2.1 :: z.val.2.2 := by simp
  have hpositive (z : Θ) : 0 < z.val.2.1.arity := positive ⟨_, z.property⟩ _ (hm z)
  have hsize (z : Θ) : z.val.2.1.arity ≤ L := by
    have h := size ⟨_, z.property⟩
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
    omega
  have hNext : ActiveBoundedAxisV3 1 (fun i t (w : (z : Θ) × RankedSlot
      z.val.2.1.history.vertices z.val.2.1.arity) => (R i t w.1).read w.2) := by
    simpa only [hRead] using hF.getD (fun w : (z : Θ) × RankedSlot
      z.val.2.1.history.vertices z.val.2.1.arity => revisedContext w.1 w.2)
  have hEval := ActiveBoundedAxisV3.rankedSourceEvaluation (D := D) (L := L)
    (fun z : Θ => z.val.2.1.history.skeleton) hpositive hsize hNext
    (fun t ht z => by rw [hR]; exact sections c moves _ _ _ z.property t ht)
  let rows (z : Reached A start (c :: moves)) : List Θ := contexts [] z.val (by simpa using z.property)
  have hRows (z : Reached A start (c :: moves)) : (rows z).length ≤ L := by
    rw [show (rows z).length = z.val.length from contexts_length [] z.val _]
    apply le_trans _ (size z)
    have h := positive z
    generalize z.val = xs at h ⊢
    induction xs with
    | nil => simp
    | cons X tail ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hX := h X (by simp)
        have ht := ih (fun Y hy => h Y (List.mem_cons_of_mem _ hy))
        omega
  have hSum := boundedAxis_listSum hEval rows hRows
  let scale : Reached A start (c :: moves) → ℝ := fun _ => incidentVariance D / 2
  refine ⟨_, hSum.weight scale ⟨|incidentVariance D / 2|, abs_nonneg _, fun _ => le_rfl⟩, ?_⟩
  intro t z
  change scale z * ((rows z).map (fun s : Θ =>
    rankedSourceEvaluation D s.val.2.1.history.skeleton (R 0 t s))).sum = _
  simp only [scale, rows, hR]
  have he := context_sum [] z.val (by simpa using z.property) (splitSourceJet A t false moves)
  change incidentVariance D / 2 * _ =
    incidentVariance D / 2 * splitSourceProduct A c false (splitSourceJet A t false moves) z.val
  exact congrArg (incidentVariance D / 2 * ·) (by
    simpa only [List.nil_append, splitEvaluationFor, activeSplitTestsV3] using he)

theorem mixedCubic_contDiffOn_of_rankSections {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (start : List (SplitRawTreeTest D)) {L : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ X ∈ start, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B)
    (sections : MixedCubicRankSections A start) :
    ContDiffOn ℝ 1 (fun t => splitSourceJet A t false [0, 1, 1] start) (Icc 0 1) := by
  have build (moves : List (Fin 2)) :
      ∃ F : ℕ → ℝ → Reached A start moves → ℝ, ActiveBoundedAxisV3 1 F ∧
        ∀ t z, F 0 t z = splitSourceJet A t false moves z.val := by
    induction moves with
    | nil =>
        have hb : 1 ≤ B * 2 ^ 3 := by norm_num; linarith
        obtain ⟨F, hF, h⟩ := splitSourceJet_nil_boundedAxis repeatedSourceJet Marked.rawNormalizationV4
          dom realized (n := 1) (L := L + 6) (by decide) hb (fun (z : Reached A start []) => z.val)
          (fun z => by simpa using (mixedCubicReach_bounds z.property hB size tests).2.1)
          (fun z X hX => by simpa using (mixedCubicReach_bounds z.property hB size tests).2.2 X hX)
        exact ⟨F, hF, fun t z => h t z false⟩
    | cons c moves ih =>
        obtain ⟨F, hF, hz⟩ := ih
        exact step_boundedAxis sections c moves (L + 6)
          (fun z => (Nat.le_add_right _ _).trans (mixedCubicReach_bounds z.property hB size tests).2.1)
          (fun z X hX => ((mixedCubicReach_bounds z.property hB size tests).2.2 X hX).1) hF hz
  obtain ⟨F,hF,h⟩ := build [0,1,1]
  exact (hF.contDiffOn ⟨start, .root⟩).congr (fun t _ => (h t ⟨start, .root⟩).symm)

def mixedCubicOneOriginalFactors (D : Trial) (H : HistoryTree 2) : List (SplitRawTreeTest D) :=
  [⟨2, H, fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1), fun _ => 1⟩]

def mixedCubicProtectedFactors (D : Trial) (q : Level) (H : HistoryTree 4) (separate : Bool) :
    List (SplitRawTreeTest D) :=
  let probe := fun (σ : Fin 4 → SourceSpin D) => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let rest := fun (σ : Fin 4 → SourceSpin D) => rawProtectedTest D q false (σ 2) (σ 3)
  if separate then [⟨4, H, probe, fun _ => 1⟩, ⟨4, H, fun _ => 1, rest⟩]
  else [⟨4, H, probe, rest⟩]

theorem mixedCubicOneOriginalFactorBounds (D : Trial) (H : HistoryTree 2) :
    ((mixedCubicOneOriginalFactors D H).map SplitRawTreeTest.arity).sum ≤ 2 ∧
      ∀ X ∈ mixedCubicOneOriginalFactors D H, 0 < X.arity ∧
        (∀ σ, |X.scalarTest σ| ≤ 1) ∧ ∀ σ, |X.restTest σ| ≤ 1 := by
  constructor
  · simp [mixedCubicOneOriginalFactors]
  · intro X hX
    simp only [mixedCubicOneOriginalFactors, List.mem_singleton] at hX
    subst X
    simp [abs_mul, abs_probeFeature]

theorem mixedCubicProtectedFactorBounds (D : Trial) (q : Level) (H : HistoryTree 4) (separate : Bool) :
    let B := 1 + (endpointWidth D.N + |clipMean D q|)
    1 ≤ B ∧ ((mixedCubicProtectedFactors D q H separate).map SplitRawTreeTest.arity).sum ≤ 8 ∧
      ∀ X ∈ mixedCubicProtectedFactors D q H separate, 0 < X.arity ∧
        (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B := by
  let B := 1 + (endpointWidth D.N + |clipMean D q|)
  change 1 ≤ B ∧ _
  have hB : 1 ≤ B := le_add_of_nonneg_right (by unfold endpointWidth; positivity)
  have hp (σ : Fin 4 → SourceSpin D) : |sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)| ≤ B := by
    simpa only [abs_mul, abs_probeFeature, mul_one] using hB
  have hr (σ : Fin 4 → SourceSpin D) : |rawProtectedTest D q false (σ 2) (σ 3)| ≤ B :=
    (abs_rawProtectedTest_rest D q _ _).trans (by dsimp [B]; linarith)
  have hconst : |(1 : ℝ)| ≤ B := by simpa only [abs_one] using hB
  refine ⟨hB, ?_, ?_⟩
  · cases separate <;> norm_num [mixedCubicProtectedFactors]
  · intro X hX
    cases separate
    · simp only [mixedCubicProtectedFactors, Bool.false_eq_true, ite_false, List.mem_singleton] at hX
      subst X
      exact ⟨by change 0 < 4; decide, hp, hr⟩
    · simp only [mixedCubicProtectedFactors, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact ⟨by change 0 < 4; decide, hp, fun _ => hconst⟩
      · exact ⟨by change 0 < 4; decide, fun _ => hconst, hr⟩

theorem oneOriginalMixedCubicAxis_of_sections {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (H : HistoryTree 2) (sections : MixedCubicRankSections A (mixedCubicOneOriginalFactors D H)) :
    ContDiffOn ℝ 1 (fun t => splitSourceJet A t false [0,1,1] (mixedCubicOneOriginalFactors D H))
      (Icc 0 1) :=
  mixedCubic_contDiffOn_of_rankSections dom realized _ le_rfl
    (mixedCubicOneOriginalFactorBounds D H).1 (mixedCubicOneOriginalFactorBounds D H).2 sections

theorem protectedMixedCubicAxis_of_sections {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (q : Level) (H : HistoryTree 4)
    (jointSections : MixedCubicRankSections A (mixedCubicProtectedFactors D q H false))
    (separateSections : MixedCubicRankSections A (mixedCubicProtectedFactors D q H true)) :
    ContDiffOn ℝ 1 (fun t => splitSourceJet A t false [0,1,1] (mixedCubicProtectedFactors D q H false) -
      splitSourceJet A t false [0,1,1] (mixedCubicProtectedFactors D q H true)) (Icc 0 1) := by
  obtain ⟨hb, hsize, htest⟩ := mixedCubicProtectedFactorBounds D q H false
  obtain ⟨_, hsize', htest'⟩ := mixedCubicProtectedFactorBounds D q H true
  exact (mixedCubic_contDiffOn_of_rankSections dom realized _ hb hsize htest jointSections).sub
    (mixedCubic_contDiffOn_of_rankSections dom realized _ hb hsize' htest' separateSections)

end SKUpper.Route.MarkedHeat
