module
public import SKUpper.Assemblies.VI.ReservedClassSevenNativeMarginalsV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
namespace SKUpper

private def ReservedBoundedObs {A : Type*} [MeasurableSpace A] (f : A → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

private theorem ReservedBoundedObs.const {A : Type*} [MeasurableSpace A] (a : ℝ) :
    ReservedBoundedObs (fun _ : A => a) := ⟨measurable_const, |a|, fun _ => le_rfl⟩

private theorem ReservedBoundedObs.sub {A : Type*} [MeasurableSpace A] {f g : A → ℝ}
    (hf : ReservedBoundedObs f) (hg : ReservedBoundedObs g) : ReservedBoundedObs (fun x => f x - g x) := by
  obtain ⟨mf, C, bC⟩ := hf
  obtain ⟨mg, B, bB⟩ := hg
  refine ⟨mf.sub mg, C+B, fun x => ?_⟩
  calc
    _ ≤ |f x - 0| + |(0:ℝ) - g x| := abs_sub_le _ _ _
    _ ≤ _ := by simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (bC x) (bB x)

private theorem ReservedBoundedObs.mul {A : Type*} [MeasurableSpace A] {f g : A → ℝ}
    (hf : ReservedBoundedObs f) (hg : ReservedBoundedObs g) : ReservedBoundedObs (fun x => f x * g x) := by
  obtain ⟨mf, C, bC⟩ := hf
  obtain ⟨mg, B, bB⟩ := hg
  refine ⟨mf.mul mg, C*B, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (bC x) (bB x) (abs_nonneg _) ((abs_nonneg _).trans (bC x))

private theorem ReservedBoundedObs.clip {A : Type*} [MeasurableSpace A] {b f : A → ℝ}
    (hb : ReservedBoundedObs b) (hf : Measurable f) : ReservedBoundedObs (fun x => clip (b x) (f x)) := by
  obtain ⟨mb, C, hC⟩ := hb
  refine ⟨mb.neg.max (mb.min hf), C, fun x => ?_⟩
  refine (abs_le.mpr ?_).trans (hC x)
  unfold SKUpper.clip
  constructor
  · exact (neg_le_neg (le_abs_self _)).trans (le_max_left _ _)
  · exact max_le (neg_le_abs _) ((min_le_left _ _).trans (le_abs_self _))

private theorem ReservedBoundedObs.integrable {A : Type*} [MeasurableSpace A] {f : A → ℝ}
    {ν : Measure A} [IsFiniteMeasure ν] (hf : ReservedBoundedObs f) : Integrable f ν := by
  obtain ⟨hm, C, bC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (.of_forall bC)

set_option maxHeartbeats 700000 in
private theorem reservedSummand_enteringBound (D : Trial) {k l : ℕ} (q : Level) (slot : Fin l) :
    ReservedBoundedObs (fun y : ObservedTreeSample D.N k l => enteringSelf D q y.1 (y.2.2 slot)) := by
  let A := ObservedTreeSample D.N k l
  let f : Couplings D.N × (Fin D.N → ℝ) → ℝ := fun p => enteringSelf D q p.1 p.2
  let read : A → Couplings D.N × (Fin D.N → ℝ) := fun y => (y.1, y.2.2 slot)
  have hfield : Measurable (fun y : A => y.2.2 slot) :=
    (measurable_pi_apply slot).comp measurable_snd.snd
  have hp : Measurable read := measurable_fst.prodMk hfield
  have hf : Measurable f := reservedEnteringSelf_measurable D q
  change ReservedBoundedObs (f ∘ read)
  refine ⟨hf.comp hp, 1, ?_⟩
  intro y
  change |enteringSelf D q y.1 (y.2.2 slot)| ≤ 1
  obtain ⟨h₀,h₁⟩ := reservedEnteringSelf_bounds D q y.1 (y.2.2 slot)
  rw [abs_of_nonneg h₀]
  exact h₁

private theorem reservedSummand_overlapBound (D : Trial) {k l : ℕ} (p : Fin k × Fin k) :
    ReservedBoundedObs (fun y : ObservedTreeSample D.N k l => overlap D.N (y.2.1 p.1) (y.2.1 p.2)) := by
  have hp : Measurable (fun y : ObservedTreeSample D.N k l => (y.2.1 p.1, y.2.1 p.2)) :=
    ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)).comp measurable_snd.fst
  have hOverlap : Measurable (fun s : Configuration D.N × Configuration D.N => overlap D.N s.1 s.2) :=
    measurable_of_finite _
  exact ⟨hOverlap.comp hp, 1, fun y => abs_vectorOverlap_le_one D.positiveSize (y.2.1 p.1) (y.2.1 p.2)⟩

private theorem reservedSummand_partBound (D : Trial) {k l : ℕ} (G : OriginalTree k)
    (p : Fin k × Fin k) (slot : Fin l) (part : OverlapPart) :
    ReservedBoundedObs (fun y : ObservedTreeSample D.N k l =>
      physicalPairPart D G p y.1 y.2.1 (y.2.2 slot) part) := by
  cases part
  · exact (reservedSummand_enteringBound D (pairMeet G p) slot).sub (.const _)
  · exact (reservedSummand_overlapBound D p).sub (reservedSummand_enteringBound D (pairMeet G p) slot)

private theorem reservedReplacementPartBound {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart)
    (rawError : Bool) : ReservedBoundedObs (fun y =>
      let t := reservedReplacementPair (D := D) q a X originalFirst fresh rawError y
      t.1 * t.2) := by
  let G := X.history.original
  let p := if originalFirst then X.first else X.second
  let slot : Fin 3 := if originalFirst then 1 else 2
  let Y := fun y : ObservedTreeSample D.N X.arity 3 =>
    physicalPairPart D G p y.1 y.2.1 (y.2.2 slot) .prefix
  let Q := fun y : ObservedTreeSample D.N X.arity 3 => enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q
  have hY : ReservedBoundedObs Y := reservedSummand_partBound D G p slot .prefix
  have hQ : ReservedBoundedObs Q := (reservedSummand_enteringBound D q 0).sub (.const _)
  have hRad : ReservedBoundedObs (fun y => 2*|Q y| + a) := by
    obtain ⟨hm, C, hC⟩ := hQ
    refine ⟨(hm.abs.const_mul 2).add_const a, 2*C+|a|, fun y => ?_⟩
    calc
      _ ≤ |2 * (|Q y|)| + |a| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_abs, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]; linarith only [hC y]
  have hU : ReservedBoundedObs (reservedWholeSlot (D := D) a q X originalFirst) := by
    have h := (((ReservedBoundedObs.const (A := ObservedTreeSample D.N X.arity 3) (endpointWidth D.N)).clip hQ.1).mul
      (hRad.clip hY.1)).sub ((ReservedBoundedObs.const (clipMean D q)).mul hY)
    cases originalFirst <;> exact h
  let raw := fun y : ObservedTreeSample D.N X.arity 3 =>
    overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) - expectedSelfOverlap D q
  have hRaw : ReservedBoundedObs raw := (reservedSummand_overlapBound D (X.original 2, X.original 3)).sub (.const _)
  have hF : ReservedBoundedObs (reservedClassSevenFreshV2 (D := D) X originalFirst fresh) :=
    reservedSummand_partBound D G (if originalFirst then X.second else X.first)
      (if originalFirst then 2 else 1) fresh
  have hProtected : ReservedBoundedObs (fun y : ObservedTreeSample D.N X.arity 3 =>
      physicalProtectedPart q X y .whole) :=
    ((ReservedBoundedObs.const (endpointWidth D.N)).clip hRaw.1).sub (.const _)
  cases rawError
  · exact (hU.sub (.const _)).mul hF
  · exact ((hProtected.mul hY).sub hU).mul hF

theorem reservedClassSevenMomentOnV2_of_native (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {H : HistoryTree 4} (q : Level) (a : ℝ) (X : ConnectedSummand H)
    (hFirst : X.first.1 ≠ X.first.2) (hSecond : X.second.1 ≠ X.second.2)
    (originalFirst : Bool) (fresh : OverlapPart) :
    ReservedClassSevenMomentOnV2 (D := D) q a X originalFirst fresh := by
  let G := X.history.original
  let path : Fin 3 → Fin X.arity := fun i => if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let marks : Fin 3 → Level := fun i => if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let slot : Fin 3 := if originalFirst then 2 else 1
  let ab := if originalFirst then X.second else X.first
  let P := physicalSummandLaw D X 2 3
  have hRaw := (row D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure P := Marked.observedTreeLaw_probability (physicalRow D) G path marks hRaw
  have hmark : marks slot = pairMeet G ab := by cases originalFirst <;> simp [marks, slot, ab]
  have hdistinct : ab.1 ≠ ab.2 := by cases originalFirst <;> assumption
  have hMean := reservedObservedPair_meansV2 row semigroup fork pair D K tag domain hρ G path marks slot
    ab.1 ab.2 hdistinct hmark
  have hs : Integrable (fun y => enteringSelf D (pairMeet G ab) y.1 (y.2.2 slot)) P :=
    (reservedSummand_enteringBound D (pairMeet G ab) slot).integrable
  have hO : Integrable (fun y => overlap D.N (y.2.1 ab.1) (y.2.1 ab.2)) P := (reservedSummand_overlapBound D ab).integrable
  have hS : (∫ y, enteringSelf D (pairMeet G ab) y.1 (y.2.2 slot) ∂P) = expectedSelfOverlap D (pairMeet G ab) := by
    rw [← hmark]
    exact hMean.1
  have hT : (∫ y, overlap D.N (y.2.1 ab.1) (y.2.1 ab.2) ∂P) = expectedSelfOverlap D (pairMeet G ab) := by
    rw [← hmark]
    exact hMean.2
  refine ⟨(reservedSummand_partBound D G ab slot fresh).integrable, ?_, fun raw =>
    (reservedReplacementPartBound q a X originalFirst fresh raw).integrable⟩
  cases fresh
  · change (∫ y, enteringSelf D (pairMeet G ab) y.1 (y.2.2 slot) - expectedSelfOverlap D (pairMeet G ab) ∂P) = 0
    rw [integral_sub hs (integrable_const _), hS]
    simp
  · change (∫ y, overlap D.N (y.2.1 ab.1) (y.2.1 ab.2) - enteringSelf D (pairMeet G ab) y.1 (y.2.2 slot) ∂P) = 0
    rw [integral_sub hO hs, hT, hS, sub_self]

theorem reservedClassSevenFreshMarginalV2_of_native
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement) :
    ReservedClassSevenFreshMarginalV2Statement := by
  intro D K tag i π a C G V domain _ _
  unfold ReservedClassSevenAtChosenCopiesV2
  refine .of_forall fun z tied h => ?_
  let A := (Classical.choice h).val
  intro u v first
  dsimp only
  intro _ _ fresh
  have h₁ : (A.summand u v).first.1 ≠ (A.summand u v).first.2 :=
    ((v.apply (A.second u)).keep.spin_injective.ne (u.apply A.first).distinct)
  have h₂ : (A.summand u v).second.1 ≠ (A.summand u v).second.2 :=
    (v.apply (A.second u)).distinct
  exact reservedClassSevenMomentOnV2_of_native row semigroup fork pair D K tag
    ⟨domain.1.1, domain.1.2.1, domain.1⟩ domain.2.1 z.2 (min a 1) (A.summand u v) h₁ h₂ first fresh

theorem reservedClassSevenSignedExhaustionV2_of_native
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    (ranks : ReservedClassSevenRankIntegrabilityV2Statement) : ReservedClassSevenSignedExhaustionV2Statement :=
  reservedClassSevenSignedExhaustionV2_of_deps
    (reservedClassSevenFreshMarginalV2_of_native row semigroup fork pair) ranks

end SKUpper
