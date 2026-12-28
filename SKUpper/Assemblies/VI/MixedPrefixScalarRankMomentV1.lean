module
public import SKUpper.Assemblies.VI.ReservedCanonicalScalarVariationClosedV1
import all SKUpper.Assemblies.VI.ReservedCanonicalScalarMomentV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Classical ENNReal

namespace SKUpper.Route

open Marked.NativeSchedule

open private scalarPairMoment_of_fixedHistory
  from SKUpper.Assemblies.VI.ReservedCanonicalScalarMomentV1

def nativeRowActualSummand {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
    (g : AllGeometry choices) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) :
    ConnectedSummand (F.history z.1.1) :=
  let M := scheduledRowMovesV1 (J.row g) z
  ⟨M.second.arity,M.second.after,M.second.keep.spin ∘ M.first.keep.spin,
    (M.second.keep.spin M.first.first,M.second.keep.spin M.first.second),
    (M.second.first,M.second.second)⟩

theorem nativeRowActualSummand_history
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
    (g : AllGeometry choices) (z : J.occupied) :
    let X := nativeRowActualSummand J g z.val
    ∃ d : X.arity = J.secondCell.template.arity,
      cast (congrArg HistoryTree d) X.history = J.secondCell.output.history (J.lift z) ∧
      Fin.cast d ∘ X.original = J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin ∧
      (Fin.cast d X.first.1,Fin.cast d X.first.2) =
        (J.secondCell.template.keep.spin J.firstCell.template.first,
          J.secondCell.template.keep.spin J.firstCell.template.second) ∧
      (Fin.cast d X.second.1,Fin.cast d X.second.2) =
        (J.secondCell.template.first,J.secondCell.template.second) := by
  let p := J.lift z
  let Y := nativeRowActualSummand J g (J.flatten p)
  have h : ∃ d : Y.arity = J.secondCell.template.arity,
      cast (congrArg HistoryTree d) Y.history = J.secondCell.output.history p ∧
      Fin.cast d ∘ Y.original = J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin ∧
      (Fin.cast d Y.first.1,Fin.cast d Y.first.2) =
        (J.secondCell.template.keep.spin J.firstCell.template.first,
          J.secondCell.template.keep.spin J.firstCell.template.second) ∧
      (Fin.cast d Y.second.1,Fin.cast d Y.second.2) =
        (J.secondCell.template.first,J.secondCell.template.second) :=
    J.fixedNativeHistory_of_supportV1 g p (J.lift_support z)
  unfold Y at h
  rw [J.flatten_lift z] at h
  exact h

def nativeRowFixedScalarSummand {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
    (z : J.occupied) : ConnectedSummand (F.history z.val.1.1) :=
  ⟨J.secondCell.template.arity, J.secondCell.output.history (J.lift z),
    J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin,
    (J.secondCell.template.keep.spin J.firstCell.template.first,
      J.secondCell.template.keep.spin J.firstCell.template.second),
    (J.secondCell.template.first,J.secondCell.template.second)⟩

theorem nativeRow_scalarPairMoment_eq_fixedSummand
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    {F : HistoryFamily I k} (J : RowIndex choices F) (g : AllGeometry choices)
    (z : J.occupied) (l r : Fin k) (B : Finset (Fin 3)) :
    scalarPairMoment D (nativeRowActualSummand J g z.val) l r B =
      scalarPairMoment D (nativeRowFixedScalarSummand J z) l r B := by
  obtain ⟨d,hh,ho,hf,hs⟩ := nativeRowActualSummand_history J g z
  exact scalarPairMoment_of_fixedHistory D _ _ d hh ho hf hs l r B

theorem nativeRow_scalarPairMoment_eq_occupiedForkTree
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {F : HistoryFamily I k} (J : RowIndex choices F) (g : AllGeometry choices)
    (z : J.occupied) (l r : Fin k) (B : Finset (Fin 3)) :
    let X := nativeRowFixedScalarSummand J z
    scalarPairMoment D (nativeRowActualSummand J g z.val) l r B =
      (scalarOccupiedForkTree X.history.original.tree (reservedScalarPairOccurrences X l r B)).eval
        D 0 (varianceMap D ∘ J.fixedNativeClockV1 z) 0 0 :=
  (nativeRow_scalarPairMoment_eq_fixedSummand J g z l r B).trans
    (scalarPairMoment_eq_occupiedForkTree rows D clock mass (nativeRowFixedScalarSummand J z) l r B)

def nativeRowTemplateScalarSummand {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) : ConnectedSummand (F.history x) :=
  ⟨J.secondCell.template.arity, J.secondCell.template.after,
    J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin,
    (J.secondCell.template.keep.spin J.firstCell.template.first,
      J.secondCell.template.keep.spin J.firstCell.template.second),
    (J.secondCell.template.first,J.secondCell.template.second)⟩

theorem nativeShapePoint_scalarPairMoment_paidModelValid
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {F : HistoryFamily I k} (J : RowIndex choices F) (g : AllGeometry choices)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (l r : Fin k) (B : Finset (Fin 3)) (f : ℝ → ℝ)
    (read : ∀ t ∈ s, f t =
      scalarPairMoment D (nativeRowActualSummand J g (shapePoint x a b (w t))) l r B) :
    let X := nativeRowTemplateScalarSummand J x
    let T := scalarOccupiedForkTree X.history.original.tree (reservedScalarPairOccurrences X l r B)
    (∃ c : ℝ, EqOn f (fun _ => c) s) ∨
      ∃ ref : ℕ → Level, ∃ lo hi : ℕ, lo ≤ hi ∧ T.paidFactorCount lo hi ≤ 6 ∧
        (∀ q ∈ (fun t => varianceMap D (freeQuantile D t)) '' s, T.PaidIntervalValid ref lo hi q 0) ∧
        EqOn f (fun t => T.evalPaidInterval D 0 ref lo hi (varianceMap D (freeQuantile D t)) 0 0) s := by
  classical
  intro X T
  by_cases live : s.Nonempty
  · obtain ⟨u,hu⟩ := live
    let c (t : ℝ) : ℕ → Level :=
      if ht : t ∈ s then J.fixedNativeClockV1 ⟨shapePoint x a b (w t),domain t ht⟩
      else X.history.original.level
    let n := X.history.original.depth
    let Q (t : ℝ) := varianceMap D ∘ c t
    let ref := Q u
    have on (t : ℝ) (ht : t ∈ s) :
        c t = J.fixedNativeClockV1 ⟨shapePoint x a b (w t),domain t ht⟩ := dite_eq_left ht
    have anti (t : ℝ) (ht : t ∈ s) : Antitone (c t) := by
      rw [on t ht]
      exact (J.secondCell.output.history (J.lift ⟨_,domain t ht⟩)).original.schedule.1
    have hDepth (d : ℕ) (hd : d ∈ T.depths) : d ≤ n :=
      scalarOccupiedForkTree_depth_le X.history.original.tree (reservedScalarPairOccurrences X l r B) hd
    have base (t : ℝ) (ht : t ∈ s) : f t = T.eval D 0 (Q t) 0 0 := by
      rw [read t ht, show Q t = varianceMap D ∘
        J.fixedNativeClockV1 ⟨shapePoint x a b (w t),domain t ht⟩ from
          congrArg (fun P => varianceMap D ∘ P) (on t ht)]
      exact nativeRow_scalarPairMoment_eq_occupiedForkTree rows clock mass J g
        ⟨shapePoint x a b (w t),domain t ht⟩ l r B
    have forkClock (d : ℕ) (hd : d ∈ T.depths) :
        FixedRankLevelOn D s (fun t => c t d) := by
      obtain ⟨p,_,v,_,he⟩ := scalarOccupiedForkTree_depth_is_common X.history.original.tree
        (reservedScalarPairOccurrences X l r B) d hd
      have hp : X.history.original.labels (X.history.original.labels.symm p) = p :=
        X.history.original.labels.apply_symm_apply p
      have hv : X.history.original.labels (X.history.original.labels.symm v) = v :=
        X.history.original.labels.apply_symm_apply v
      apply canonicalScheduledRow_commonDepth_shapePoint_on g J x a b s w hw domain
        (X.history.original.labels.symm p) (X.history.original.labels.symm v)
      intro t ht
      rw [on t ht]
      exact congrArg (J.fixedNativeClockV1 ⟨shapePoint x a b (w t),domain t ht⟩)
        (he.trans (congrArg₂ (observationCommonLevel X.history.original.tree) hp hv).symm)
    have fixed (d : ℕ) (hd : d ∈ T.depths) (h : ¬ PaidDepthOn s c (freeQuantile D) d)
        (t : ℝ) (ht : t ∈ s) : Q t d = ref d := by
      rcases forkClock d hd with hpaid | ⟨y,hy⟩
      · exact (h hpaid).elim
      · exact congrArg (varianceMap D) ((hy ht).trans (hy hu).symm)
    by_cases hasPaid : ∃ d ≤ n, PaidDepthOn s c (freeQuantile D) d
    · obtain ⟨lo,hi,hle,hhi,hband⟩ := paidDepthOn_finiteInterval anti n hasPaid
      have received (t : ℝ) (ht : t ∈ s) :
          T.PaidIntervalValid ref lo hi (varianceMap D (freeQuantile D t)) 0 ∧
          f t = T.evalPaidInterval D 0 ref lo hi (varianceMap D (freeQuantile D t)) 0 0 := by
        let z : J.occupied := ⟨shapePoint x a b (w t),domain t ht⟩
        have hp (d : ℕ) (h₁ : lo ≤ d) (h₂ : d ≤ hi) :
            Q t d = varianceMap D (freeQuantile D t) :=
          congrArg (varianceMap D) ((hband d (h₂.trans hhi)).2 ⟨h₁,h₂⟩ ht)
        have hfix (d : ℕ) (hd : d ∈ T.depths) (hout : d < lo ∨ hi < d) : Q t d = ref d :=
          fixed d hd (fun e => by
            have he := (hband d (hDepth d hd)).1 e
            omega) t ht
        have hmono : Antitone (Q t) := clock.2.2.2.2.1.monotone.comp_antitone (anti t ht)
        have h0 : Q t n = 0 := by
          change varianceMap D (c t n) = 0
          rw [on t ht]
          have hNative : J.fixedNativeClockV1 z n = 0 :=
            (J.secondCell.output.history (J.lift z)).original.schedule.2.2
          rw [hNative, clock.2.2.2.2.2.1]
        have hv : T.ValidAt (Q t) 0 := h0 ▸
          scalarOccupiedForkTree_validAt (Q t) hmono X.history.original.tree
            (reservedScalarPairOccurrences X l r B)
        have hord : T.OrderedDepths := scalarOccupiedForkTree_orderedDepths X.history.original.tree
          (reservedScalarPairOccurrences X l r B)
        refine ⟨T.paidIntervalValid_of_schedule (Q t) ref hord 0 _ lo hi hle hmono hp hfix hv,?_⟩
        exact (base t ht).trans (T.eval_eq_evalPaidInterval D
          (responseScalarRow_admissibleV5 D clock mass) 0 (Q t) ref hord 0 _ lo hi hle hmono hp hfix hv 0)
      refine Or.inr ⟨ref,lo,hi,hle,scalarPairMoment_globalPaidFactors_card_le_six X l r B lo hi,?_,?_⟩
      · rintro q ⟨t,ht,rfl⟩
        exact (received t ht).1
      · exact fun t ht => (received t ht).2
    · refine Or.inl ⟨T.eval D 0 ref 0 0,fun t ht => ?_⟩
      rw [base t ht]
      exact congrFun (T.eval_congr D 0 (Q t) ref
        (fun d hd => fixed d hd (fun h => hasPaid ⟨d,hDepth d hd,h⟩) t ht) 0) 0
  · exact Or.inl ⟨0,fun t ht => (live ⟨t,ht⟩).elim⟩

theorem nativeShapePoint_scalarPairMoment_variation
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (C : ℝ) (hC : 1 ≤ C) (block : ScalarConnectedBlockVariation D 0 C)
    {F : HistoryFamily I k} (J : RowIndex choices F) (g : AllGeometry choices)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (l r : Fin k) (B : Finset (Fin 3)) (f : ℝ → ℝ)
    (read : ∀ t ∈ s, f t =
      scalarPairMoment D (nativeRowActualSummand J g (shapePoint x a b (w t))) l r B) :
    eVariationOn f s ≤ ENNReal.ofReal (C * 36) := by
  let X := nativeRowTemplateScalarSummand J x
  let T := scalarOccupiedForkTree X.history.original.tree (reservedScalarPairOccurrences X l r B)
  rcases nativeShapePoint_scalarPairMoment_paidModelValid rows clock mass J g x a b s w hw domain l r B f read with
    ⟨c,he⟩ | ⟨ref,lo,hi,_,count,valid,he⟩
  · rw [eVariationOn.eq_of_eqOn he]
    simp [eVariationOn]
  · let φ := fun t : ℝ => varianceMap D (freeQuantile D t)
    let value := fun q => T.evalPaidInterval D 0 ref lo hi q 0 0
    have hmono : Monotone φ :=
      clock.2.2.2.2.1.monotone.comp (QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s)
    rw [eVariationOn.eq_of_eqOn (show EqOn f (value ∘ φ) s from he)]
    apply (eVariationOn.comp_le_of_monotoneOn value φ (hmono.monotoneOn s)
      (fun _ ht => mem_image_of_mem φ ht)).trans
    apply (T.evalPaidInterval_variation D (responseScalarRow_admissibleV5 D clock mass)
      0 C hC block ref lo hi (φ '' s) 0 valid 0).trans
    apply ENNReal.ofReal_le_ofReal
    have hcount : (T.paidFactorCount lo hi : ℝ) ≤ 6 := by exact_mod_cast count
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2).trans_eq (by norm_num)) (zero_le_one.trans hC)

end SKUpper.Route
