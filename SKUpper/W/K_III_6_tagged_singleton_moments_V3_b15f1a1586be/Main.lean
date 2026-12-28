module
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Definitions.Tree
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Assemblies.III.TaggedDisconnectedV3
public import SKUpper.Marked.TwoAppends
public import SKUpper.Marked.GenealogyAttach
import all SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.MarkedAdapters.FixedObservedPruningV3
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3

noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Classical BigOperators NNReal

namespace SKUpper
open TaggedDisconnectedV3

private theorem smObsSelf {j : ℕ} (T : FiniteTerminalGenealogy j) :
    ∀ a : ObservationLeaf T, observationCommonLevel T a a = 0 := by
  induction T with
  | leaf => intro a; rfl
  | advance T ih => intro a; exact ih a
  | fork T U ihT ihU =>
    intro a
    rcases a with a | a
    · exact ihT a
    · exact ihU a

private theorem smObsComm {j : ℕ} (T : FiniteTerminalGenealogy j) :
    ∀ a b : ObservationLeaf T, observationCommonLevel T a b = observationCommonLevel T b a := by
  induction T with
  | leaf => intro a b; rfl
  | advance T ih => intro a b; exact ih a b
  | fork T U ihT ihU =>
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact ihT a b
    · rfl
    · rfl
    · exact ihU a b

private theorem smMeetSelf {j : ℕ} (q : ℕ → Level) (hq : q 0 = 1) (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) : meetLevel q a a = 1 := by
  unfold meetLevel
  rw [smObsSelf T a, hq]

private theorem smMeetComm {j : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (a b : SpinAddress T) : meetLevel q a b = meetLevel q b a := by
  unfold meetLevel
  rw [smObsComm T a b]

private def smSchedule (v : Level) : ℕ → Level
  | 0 => 1
  | 1 => v
  | _ => 0

private theorem smSchedAnti (v : Level) : Antitone (smSchedule v) := by
  intro i j hij
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp only [smSchedule] <;>
    first
    | exact le_rfl
    | exact v.property.2
    | exact zero_le_one
    | exact v.property.1
    | omega

private def smForkTree : FiniteTerminalGenealogy 2 :=
  .advance (.fork (.advance .leaf) (.advance .leaf))

private def smForkLabels : Fin 2 ≃ SpinAddress smForkTree where
  toFun i := if i = 0 then .inl () else .inr ()
  invFun
    | .inl _ => 0
    | .inr _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with x | x
    · cases x; rfl
    · cases x; rfl

private abbrev smCanon (v : Level) : OriginalTree 2 :=
  ⟨2, smForkTree, smSchedule v, ⟨smSchedAnti v, rfl, rfl⟩, smForkLabels⟩

private theorem smCanon_meet01 (v : Level) :
    meetLevel (smSchedule v) (smForkLabels 0) (smForkLabels 1) = v := rfl

private theorem smCanon_meet10 (v : Level) :
    meetLevel (smSchedule v) (smForkLabels 1) (smForkLabels 0) = v := rfl

private abbrev smRetime {k : ℕ} (D : Trial) (hm : Monotone (varianceMap D))
    (h0 : varianceMap D 0 = 0) (h1 : varianceMap D 1 = 1) (G : OriginalTree k) :
    OriginalTree k :=
  { depth := G.depth, tree := G.tree, level := varianceMap D ∘ G.level,
    schedule := ⟨hm.comp_antitone G.schedule.1,
      by simp [Function.comp_apply, G.schedule.2.1, h1],
      by simp [Function.comp_apply, G.schedule.2.2, h0]⟩,
    labels := G.labels }

private theorem smAdmissible (D : Trial) (clock : VarianceClockGeometry D)
    (floor : imageProfile D ∈ scalarFloor D.s) : AdmissibleRow (responseScalarRow D) := by
  have hSpeed : 0 ≤ scalarSpeed D := clock.2.2.1.le
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, floor, fun _ => le_rfl,
    fun _ => ?_⟩
  change scalarSpeed D * (0 : ℝ) = 0 ∧ Monotone (fun q : Level => scalarSpeed D * (q : ℝ)) ∧
    ∃ C : ℝ≥0, LipschitzWith C (fun q : Level => scalarSpeed D * (q : ℝ))
  refine ⟨mul_zero _, fun _ _ h => mul_le_mul_of_nonneg_left h hSpeed, ?_⟩
  have lin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp lin⟩

private def smMoment (D : Trial) {k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration 1) → ℝ) : ℝ :=
  ∫ z, F (fun i => spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (G.labels i) z.2)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

private theorem smMoment_eq_obs (D : Trial) {k : ℕ} (hm : Monotone (varianceMap D))
    (h0 : varianceMap D 0 = 0) (h1 : varianceMap D 1 = 1) (G : OriginalTree k)
    (F : (Fin k → Configuration 1) → ℝ) :
    smMoment D G F = ∫ y, F y.2.1 ∂observedTreeLaw (responseScalarRow D)
      (smRetime D hm h0 h1 G) (Fin.elim0 : Fin 0 → Fin k) Fin.elim0 := by
  have hsample : Measurable (fun z : Couplings 1 ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample 1) (Configuration 1) G.tree =>
      (z.1, (fun i => spinAt (E := VectorBrownianSample 1) (S := Configuration 1)
          (G.labels i) z.2),
        (fun h : Fin 0 => fieldAlong (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
          (G.labels (Fin.elim0 h)) 0 z.2 (Fin.elim0 h)))) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => i.elim0))
    exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hf : Measurable (fun y : ObservedTreeSample 1 k 0 => F y.2.1) :=
    (measurable_of_finite F).comp (measurable_fst.comp measurable_snd)
  unfold smMoment observedTreeLaw
  rw [integral_map hsample.aemeasurable hf.aestronglyMeasurable]

private theorem smObsCongr (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) {k : ℕ}
    (G J : OriginalTree k)
    (hmeet : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel J.level (J.labels i) (J.labels j))
    (F : (Fin k → Configuration 1) → ℝ) :
    ∫ y, F y.2.1 ∂observedTreeLaw (responseScalarRow D) G (Fin.elim0 : Fin 0 → Fin k) Fin.elim0 =
      ∫ y, F y.2.1 ∂observedTreeLaw (responseScalarRow D) J (Fin.elim0 : Fin 0 → Fin k) Fin.elim0 := by
  rw [Marked.observedRecordSubdivisionV3 1 k 0 (responseScalarRow D) hR G J hmeet
    Fin.elim0 Fin.elim0]

private def smCanonValue (D : Trial) (v : Level) : ℝ :=
  ∫ y, Paper.spinSign (y.2.1 0 0) * Paper.spinSign (y.2.1 1 0)
    ∂observedTreeLaw (responseScalarRow D) (smCanon v) (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0

private theorem smPairValue (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (hm : Monotone (varianceMap D)) (h0 : varianceMap D 0 = 0) (h1 : varianceMap D 1 = 1)
    {n : ℕ} (G : OriginalTree n) (p1 p2 : Fin n) (hne : p1 ≠ p2) :
    smMoment D G (fun σ => Paper.spinSign (σ p1 0) * Paper.spinSign (σ p2 0)) =
      smCanonValue D (varianceMap D (pairMeet G (p1, p2))) := by
  let sel : Fin 2 → Fin n := ![p1, p2]
  have hsel : Function.Injective sel := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  obtain ⟨J, -, -, hJmeet, hJobs⟩ :=
    Marked.fixedScheduleObservedPruningV3 1 2 n (responseScalarRow D) hR
      (smRetime D hm h0 h1 G) sel hsel (by norm_num)
  have hpath : sel ∘ (Fin.elim0 : Fin 0 → Fin 2) = (Fin.elim0 : Fin 0 → Fin n) :=
    funext fun i => i.elim0
  have hobs := hJobs 0 (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0
  rw [hpath] at hobs
  have hkeep : Measurable (fun z : ObservedTreeSample 1 n 0 =>
      ((z.1, z.2.1 ∘ sel, z.2.2) : ObservedTreeSample 1 2 0)) :=
    measurable_fst.prodMk ((Measurable.of_eval fun i => (measurable_pi_apply (sel i)).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hFsel : Measurable (fun y : ObservedTreeSample 1 2 0 =>
      Paper.spinSign (y.2.1 0 0) * Paper.spinSign (y.2.1 1 0)) :=
    (measurable_of_finite (fun τ : Fin 2 → Configuration 1 =>
      Paper.spinSign (τ 0 0) * Paper.spinSign (τ 1 0))).comp (measurable_fst.comp measurable_snd)
  have hmeetC : ∀ i j : Fin 2, meetLevel J.level (J.labels i) (J.labels j) =
      meetLevel (smCanon (varianceMap D (pairMeet G (p1, p2)))).level
        ((smCanon (varianceMap D (pairMeet G (p1, p2)))).labels i)
        ((smCanon (varianceMap D (pairMeet G (p1, p2)))).labels j) := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [smMeetSelf _ J.schedule.2.1, smMeetSelf _ rfl]
    · refine (hJmeet 0 1).trans ?_
      exact (smCanon_meet01 _).symm
    · refine (hJmeet 1 0).trans ?_
      rw [smMeetComm (varianceMap D ∘ G.level) G.tree]
      exact (smCanon_meet10 _).symm
    · rw [smMeetSelf _ J.schedule.2.1, smMeetSelf _ rfl]
  calc smMoment D G (fun σ => Paper.spinSign (σ p1 0) * Paper.spinSign (σ p2 0))
      = ∫ y, Paper.spinSign (y.2.1 0 0) * Paper.spinSign (y.2.1 1 0)
          ∂observedTreeLaw (responseScalarRow D) J (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 := by
        rw [smMoment_eq_obs D hm h0 h1 G, ← hobs,
          integral_map hkeep.aemeasurable hFsel.aestronglyMeasurable]
        rfl
    _ = ∫ y, Paper.spinSign (y.2.1 0 0) * Paper.spinSign (y.2.1 1 0)
          ∂observedTreeLaw (responseScalarRow D) (smCanon (varianceMap D (pairMeet G (p1, p2))))
            (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 :=
        smObsCongr D hR J _ hmeetC (fun τ => Paper.spinSign (τ 0 0) * Paper.spinSign (τ 1 0))
    _ = smCanonValue D (varianceMap D (pairMeet G (p1, p2))) := rfl

private theorem smFirstNe {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (u : A.FirstChoice)
    (v : A.SecondChoice u) : (A.summand u v).first.1 ≠ (A.summand u v).first.2 :=
  fun h => (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective h)

private theorem smSecondNe {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (u : A.FirstChoice)
    (v : A.SecondChoice u) : (A.summand u v).second.1 ≠ (A.summand u v).second.2 :=
  fun h => (v.apply (A.second u)).distinct h

private theorem smScalarOne (D : Trial) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (a b : Fin k) :
    scalarPairMoment D X a b {1} = smMoment D X.history.original
      (fun σ => Paper.spinSign (σ X.first.1 0) * Paper.spinSign (σ X.first.2 0)) := by
  unfold scalarPairMoment smMoment
  simp only [Finset.prod_singleton]
  rfl

private theorem smScalarTwo (D : Trial) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (a b : Fin k) :
    scalarPairMoment D X a b {2} = smMoment D X.history.original
      (fun σ => Paper.spinSign (σ X.second.1 0) * Paper.spinSign (σ X.second.2 0)) := by
  unfold scalarPairMoment smMoment
  simp only [Finset.prod_singleton]
  rfl

private theorem smTagMeet {k : ℕ} {H : HistoryTree k} {ab : Fin k × Fin k} {r : Level}
    (h : atOriginalTag H ab r) : pairMeet H.original ab = r := by
  unfold atOriginalTag at h
  exact h.1

private theorem smNewRanks {v v' : ℕ} (name : ℕ) (i : Fin (v'+1))
    (c : AddressChoice v) : ∀ m ∈ newChoiceMark name i c, m.rank ≠ none := by
  cases c with
  | inl j => simp [newChoiceMark]
  | inr z => obtain ⟨j,w⟩ := z; simp [newChoiceMark]

private theorem smLegalMarks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hg : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalWithinMove D H u) :
    ∃ extras, AppendMarks (u.apply A) extras ∧ ∀ m ∈ extras, m.rank ≠ none := by
  cases u with
  | oldPair i j hij => exact ⟨[], (hg.1 i j hij).2.2.2, by simp⟩
  | oldFresh i c =>
    obtain ⟨z, _, _, _, _, hmark⟩ := hg.2.1 i c hu
    exact ⟨_, hmark, smNewRanks _ z c⟩
  | separate c e =>
    obtain ⟨z,w,_,_,_,_,_,_,hmark⟩ :=
      hg.2.2.1 c e (show legalChoice D H.skeleton c from hu.1) hu.2
    refine ⟨_, hmark, fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact smNewRanks _ z c m hm
    · exact smNewRanks _ w e m hm
  | same c =>
    obtain ⟨z,_,_,_,_,_,hmark⟩ := hg.2.2.2.1 c hu
    exact ⟨_, hmark, smNewRanks _ z c⟩
  | branch c w =>
    obtain ⟨v,z,_,_,_,_,_,_,_,_,_,hmark⟩ := hg.2.2.2.2.1 c w hu.1 hu.2.1 hu.2.2
    refine ⟨_, hmark, fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact smNewRanks _ v c m hm
    · rcases List.mem_singleton.mp hm with rfl
      simp

private theorem smPacket (D : Trial) (clock : VarianceClockGeometry D)
    (floor : imageProfile D ∈ scalarFloor D.s) {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k)
    (r s : Level) :
    ∃ g h : ℝ,
      (∀ u, legalWithinMove D A.base u → ∀ v,
        legalWithinMove D (u.apply A.first).after v → selectedTags A r s u v →
        scalarPairMoment D (A.summand u v) a b {1} = g) ∧
      (∀ u, legalWithinMove D A.base u → ∀ v,
        legalWithinMove D (u.apply A.first).after v →
        selectedMoment A a b r s {2} u v = (h * firstTagWeight A r u) * secondTagWeight A s u v) := by
  have hR : AdmissibleRow (responseScalarRow D) := smAdmissible D clock floor
  have hm : Monotone (varianceMap D) := clock.2.2.2.2.1.monotone
  have h0 : varianceMap D 0 = 0 := clock.2.2.2.2.2.1
  have h1 : varianceMap D 1 = 1 := clock.2.2.2.2.2.2.1
  refine ⟨smCanonValue D (varianceMap D r), smCanonValue D (varianceMap D s), ?_, ?_⟩
  · intro u _ v _ hsel
    have hs : atOriginalTag (A.summand u v).history (A.summand u v).first r ∧
        atOriginalTag (A.summand u v).history (A.summand u v).second s := hsel
    have key : pairMeet (A.summand u v).history.original
        ((A.summand u v).first.1, (A.summand u v).first.2) = r := smTagMeet hs.1
    rw [smScalarOne, smPairValue D hR hm h0 h1 _ _ _ (smFirstNe A u v), key]
  · intro u _ v hv
    obtain ⟨_, hm', hr'⟩ := smLegalMarks (A.secondGeometry u) v hv
    have tr := TaggedEarlierV3.keepOriginalTag (v.apply (A.second u)) hm' hr'
      (u.apply A.first).first (u.apply A.first).second r
    unfold selectedMoment
    by_cases hsel : selectedTags A r s u v
    · have hs : atOriginalTag (A.summand u v).history (A.summand u v).first r ∧
          atOriginalTag (A.summand u v).history (A.summand u v).second s := hsel
      have hf : firstTagWeight A r u = 1 := by
        unfold firstTagWeight
        dsimp only
        rw [if_pos (tr.1 hs.1)]
      have hsec : secondTagWeight A s u v = 1 := by
        unfold secondTagWeight
        dsimp only
        have h2 : atOriginalTag (v.apply (A.second u)).after
            ((v.apply (A.second u)).first, (v.apply (A.second u)).second) s := hs.2
        rw [if_pos h2]
      have key : pairMeet (A.summand u v).history.original
          ((A.summand u v).second.1, (A.summand u v).second.2) = s := smTagMeet hs.2
      rw [if_pos hsel, hf, hsec, smScalarTwo, smPairValue D hR hm h0 h1 _ _ _ (smSecondNe A u v),
        key]
      ring
    · have hzero : firstTagWeight A r u * secondTagWeight A s u v = 0 := by
        unfold firstTagWeight secondTagWeight
        dsimp only
        by_cases hf : atOriginalTag (u.apply A.first).after
            ((u.apply A.first).first, (u.apply A.first).second) r
        · rw [if_pos hf]
          by_cases hs2 : atOriginalTag (v.apply (A.second u)).after
              ((v.apply (A.second u)).first, (v.apply (A.second u)).second) s
          · have hsel' : selectedTags A r s u v := by
              unfold selectedTags
              exact ⟨tr.2 hf, hs2⟩
            exact (hsel hsel').elim
          · rw [if_neg hs2, mul_zero]
        · rw [if_neg hf, zero_mul]
      rw [if_neg hsel, mul_assoc, hzero, mul_zero]

end SKUpper

public theorem SKUpper.W.K_III_6_tagged_singleton_moments_V3_b15f1a1586be.main :
    SKUpper.OldObservationLawStatement → SKUpper.RowKernelStatement →
    SKUpper.VarianceMapTransportStatement →
    SKUpper.TaggedDisconnectedV3.SingletonMomentsV3Statement := by
  intro _old _kernel variance
  classical
  intro D K tag htag hD p hp
  have hclock : SKUpper.VarianceClockGeometry D ∧ SKUpper.VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact variance D K .hard hD
    | middle => exact variance D K .middle hD
  refine ⟨fun A => SKUpper.smPacket D hclock.1 hclock.2.2.1 A.val 0 1 p p,
    fun q _ _ A r s _ _ => SKUpper.smPacket D hclock.1 hclock.2.2.1 A.val 0 1 r s⟩
