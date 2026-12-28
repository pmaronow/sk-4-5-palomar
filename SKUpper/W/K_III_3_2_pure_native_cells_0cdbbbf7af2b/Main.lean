module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
public import SKUpper.Assemblies.III.TaylorFourthNativeCellsV2
public import SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
public import SKUpper.Marked.RankedSchedule
import all SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
import all SKUpper.Assemblies.III.TaylorOverlapTransport
import SKUpper.Marked.ClusterExitGeometry
import SKUpper.Marked.SourceChargeVertex
import QuantitativeFollowup.FoundationMartingaleContact
import QuantitativeFollowup.VectorDeficitFirstVariation
import all SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Set Filter FourPapersCommon
open scoped BigOperators ENNReal Classical ProbabilityTheory

namespace SKUpper
namespace W.K_III_3_2_pure_native_cells_0cdbbbf7af2b

open private record_test_integrable quartic_integral_le from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2

private def fourthCharge (D : Trial) (z : Level) : ℝ :=
  momentPower D z .overlap 4 + (D.N : ℝ)⁻¹ ^ 4

private theorem fourthCharge_pos (D : Trial) (z : Level) : 0 < fourthCharge D z :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun _ => by positivity)
    (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr D.positiveSize)) _)

private theorem fourthCharge_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (fourthCharge D) (freeMeasure D) := by
  let : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  exact (integrable_overlapMoment D hρ 4).add (integrable_const _)

private theorem freeCharge_integral (D : Trial) (hρ : 0 < D.ρ) :
    (∫ r : Fin 1 → ℝ, fourthCharge D (freeQuantile D (r 0)) ∂taylorCreationRankLawV2 D 1)
      = ∫ z, fourthCharge D z ∂freeMeasure D := by
  have hq : Measurable (fun r : Fin 1 → ℝ => freeQuantile D (r 0)) :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
      (measurable_pi_apply 0)
  have hmap : (taylorCreationRankLawV2 D 1).map (fun r => freeQuantile D (r 0)) =
      freeMeasure D := by
    rw [taylorCreationRankLaw_mapV2]
    simp
  apply (integral_map hq.aemeasurable ?_).symm.trans
  · rw [hmap]
  · rw [hmap]
    exact (fourthCharge_integrable D hρ).aestronglyMeasurable

private def originalCell (D : Trial) (p q : Level) (j : Fin 2)
    {P a : ℝ} (ha : |a| ≤ P) : TaylorFourthNativeCellV2 D p q P where
  rankCount := 0
  occurrence := fun _ => Sum.inl j
  meet := fun _ _ => (![p, q] : Fin 2 → Level) j
  provenance := Eventually.of_forall (fun _ _ => rfl)
  payoff := fun _ => a * fourthCharge D (![p, q] j)
  measurablePayoff := measurable_const
  fixedHistoryBound := Eventually.of_forall fun _ => by
    let c := fourthCharge D (![p, q] j)
    change |a * c| ≤ P * ∑ _ : Fin 4, c
    rw [abs_mul, abs_of_pos (fourthCharge_pos D _)]
    refine (mul_le_mul_of_nonneg_right ha (fourthCharge_pos D _).le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : 0 ≤ P := (abs_nonneg a).trans ha
    have hc : 0 ≤ c := (fourthCharge_pos D _).le
    change P * c ≤ P * ((4 : ℝ) * c)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc (by norm_num)) hp

private theorem originalCell_integral (D : Trial) (p q : Level) (j : Fin 2)
    {P a : ℝ} (ha : |a| ≤ P) :
    (∫ r, (originalCell D p q j ha).payoff r ∂taylorCreationRankLawV2 D 0) =
      a * fourthCharge D (![p,q] j) := by
  let : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  rw [show (originalCell D p q j ha).payoff = fun _ => a * fourthCharge D (![p,q] j) from rfl,
    integral_const, taylorCreationRankLawV2, measureReal_def, Measure.pi_univ]
  simp

private def freeCell (D : Trial) (p q : Level) (hρ : 0 < D.ρ)
    {P a : ℝ} (ha : |a| ≤ P) : TaylorFourthNativeCellV2 D p q P := by
  let f := fun r : Fin 1 → ℝ => fourthCharge D (freeQuantile D (r 0))
  have hf : Integrable f (taylorCreationRankLawV2 D 1) :=
    taylorCreationRank_integrableV2 0 (fourthCharge_integrable D hρ)
  refine {
    rankCount := 1
    occurrence := fun _ => .inr 0
    meet := fun r _ => freeQuantile D (r 0)
    provenance := Eventually.of_forall (fun _ _ => rfl)
    payoff := fun r => a * hf.aestronglyMeasurable.mk f r
    measurablePayoff := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.const_mul a
    fixedHistoryBound := ?_ }
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with r hr
  rw [← hr]
  change |a * f r| ≤ P * ∑ _ : Fin 4, f r
  have hc : 0 < f r := fourthCharge_pos D _
  rw [abs_mul, abs_of_pos hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx := mul_le_mul_of_nonneg_right ha hc.le
  refine hx.trans ?_
  change P * f r ≤ P * ((4 : ℝ) * f r)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc.le (by norm_num))
    ((abs_nonneg a).trans ha)

private theorem freeCell_integral (D : Trial) (p q : Level) (hρ : 0 < D.ρ)
    {P a : ℝ} (ha : |a| ≤ P) :
    (∫ r, (freeCell D p q hρ ha).payoff r ∂taylorCreationRankLawV2 D 1) =
      a * ∫ z, fourthCharge D z ∂freeMeasure D := by
  let f := fun r : Fin 1 → ℝ => fourthCharge D (freeQuantile D (r 0))
  have hf : Integrable f (taylorCreationRankLawV2 D 1) :=
    taylorCreationRank_integrableV2 0 (fourthCharge_integrable D hρ)
  change (∫ r, a * hf.aestronglyMeasurable.mk f r ∂taylorCreationRankLawV2 D 1) = _
  rw [integral_const_mul, ← integral_congr_ae hf.aestronglyMeasurable.ae_eq_mk]
  exact congrArg (a * ·) (freeCharge_integral D hρ)

private theorem cells_of_scalar_bound (D : Trial) (p q : Level) (hρ : 0 < D.ρ)
    {P s : ℝ} (hs : |s| ≤ P * (fourthCharge D p + fourthCharge D q +
      ∫ z, fourthCharge D z ∂freeMeasure D)) :
    ∃ cells : Fin 3 → TaylorFourthNativeCellV2 D p q P,
      s = ∑ i, ∫ r, (cells i).payoff r ∂taylorCreationRankLawV2 D (cells i).rankCount := by
  let budget := fourthCharge D p + fourthCharge D q + ∫ z, fourthCharge D z ∂freeMeasure D
  have hb : 0 < budget := add_pos_of_pos_of_nonneg
    (add_pos (fourthCharge_pos D p) (fourthCharge_pos D q))
    (integral_nonneg fun z => (fourthCharge_pos D z).le)
  let a := s / budget
  have ha : |a| ≤ P := by
    rw [abs_div, abs_of_pos hb]
    exact (div_le_iff₀ hb).2 hs
  refine ⟨![originalCell D p q 0 ha, originalCell D p q 1 ha, freeCell D p q hρ ha], ?_⟩
  rw [Fin.sum_univ_three]
  change s = (∫ r, (originalCell D p q 0 ha).payoff r ∂taylorCreationRankLawV2 D 0) +
    (∫ r, (originalCell D p q 1 ha).payoff r ∂taylorCreationRankLawV2 D 0) +
    (∫ r, (freeCell D p q hρ ha).payoff r ∂taylorCreationRankLawV2 D 1)
  rw [originalCell_integral, originalCell_integral, freeCell_integral]
  change s = a * fourthCharge D p + a * fourthCharge D q + a * ∫ z, fourthCharge D z ∂freeMeasure D
  rw [← mul_add, ← mul_add]
  exact (div_mul_cancel₀ s hb.ne').symm

private theorem positive_time {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) : 0 < D.ρ := by
  have hd := domain.2.2.2.2
  cases trial with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem pureNativeCells_of_charge_bound
    (bound : ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → ∀ (tag : MarkedTest) (p q : Level),
        activeOriginalDomain D tag p q → ∀ t ∈ Icc (0 : ℝ) 1,
          |taylorFourthKernelV2 D tag p q t 0| ≤ C * taylorProtectedRate D tag *
            (fourthCharge D p + fourthCharge D q + ∫ z, fourthCharge D z ∂freeMeasure D)) :
    TaylorFourthPureNativeCellsV2Statement := by
  intro β hβ
  obtain ⟨C, hC, hc⟩ := bound β hβ
  exact ⟨C, hC, 3, fun D K trial hD domain tag p q hpq t ht =>
    cells_of_scalar_bound D p q (positive_time domain) (hc D K trial hD domain tag p q hpq t ht)⟩

private theorem uniform_rest_price (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (maxArity : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial →
        ∀ (l : ℕ), 0 < l → l ≤ maxArity → ∀ (H : HistoryTree l)
          (ζ : SourceParameters) (i j : Fin l), i ≠ j →
          let q := pairMeet H.original (i,j)
          q ∈ freeSupport D → q ≠ 1 →
          originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ i) (σ j)| ^ 4) ≤
            C * fourthCharge D q := by
  choose c hpos hprice using fun l : {l : ℕ // 0 < l} =>
    sourcePositive_restMoment 4 (by decide) raw β hβ l.val l.property
  let b : ℕ → ℝ := fun l => if h : 0 < l then c ⟨l,h⟩ else 0
  let C := 1 + ∑ l ∈ Finset.range (maxArity + 1), b l
  have bnn (l : ℕ) : 0 ≤ b l := by
    unfold b
    split
    · exact (hpos _).le
    · exact le_rfl
  have hsum : 0 ≤ ∑ l ∈ Finset.range (maxArity + 1), b l :=
    Finset.sum_nonneg (fun l _ => bnn l)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro D K trial hD domain l hl hle H ζ i j hij q hq htop
  have hb : b l ≤ ∑ k ∈ Finset.range (maxArity + 1), b k :=
    Finset.single_le_sum (fun k _ => bnn k) (Finset.mem_range.mpr (by omega))
  have hc : c ⟨l,hl⟩ ≤ C := by
    dsimp only [C]
    rw [show c ⟨l,hl⟩ = b l by simp [b, hl]]
    linarith
  exact (hprice ⟨l,hl⟩ D K trial hD domain H ζ 0 i j hij hq htop).trans
    (mul_le_mul_of_nonneg_right hc (fourthCharge_pos D q).le)

namespace Contracted

private theorem prependCommonPrefix (s : FieldStep) {p xs ys : List FieldStep}
    (hx : p <+: xs) (hy : p <+: ys)
    (hmax : ∀ q, q <+: xs → q <+: ys → q <+: p) :
    s :: p <+: s :: xs ∧ s :: p <+: s :: ys ∧
    ∀ q, q <+: s :: xs → q <+: s :: ys → q <+: s :: p := by
  refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hx⟩,
    List.cons_prefix_cons.mpr ⟨rfl, hy⟩, ?_⟩
  intro q hqx hqy
  cases q with
  | nil => exact List.nil_prefix
  | cons head rest =>
    obtain ⟨rfl, hrest⟩ := List.cons_prefix_cons.mp hqx
    exact List.cons_prefix_cons.mpr ⟨rfl, hmax rest hrest (List.cons_prefix_cons.mp hqy).2⟩

private theorem commonNativePath {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    ∃ p : List FieldStep,
      fieldNodeDepth T p = some (observationCommonLevel T a b) ∧
      p <+: terminalNode T a ∧ p <+: terminalNode T b ∧
      ∀ q, q <+: terminalNode T a → q <+: terminalNode T b → q <+: p := by
  induction T with
  | leaf =>
    exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ h _ => h⟩
  | advance U ih =>
    obtain ⟨p, hp, hpa, hpb, hmax⟩ := ih a b
    exact ⟨.advance :: p, hp, prependCommonPrefix .advance hpa hpb hmax⟩
  | fork U V ihU ihV =>
    have different {s t : FieldStep} (hst : s ≠ t) {xs ys q : List FieldStep}
        (hx : q <+: s :: xs) (hy : q <+: t :: ys) : q <+: [] := by
      cases q with
      | nil => exact List.nil_prefix
      | cons head rest =>
        exact (hst ((List.cons_prefix_cons.mp hx).1.symm.trans (List.cons_prefix_cons.mp hy).1)).elim
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihU a b
      exact ⟨.left :: p, hp, prependCommonPrefix .left ha hb hmax⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihV a b
      exact ⟨.right :: p, hp, prependCommonPrefix .right ha hb hmax⟩

private theorem ascentFromParent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascend T (T.parent i) n = ascend T i (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih]

private theorem contractionIndexStep {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree (p ++ [s]) = some b)
    (hne : (C.point (p ++ [s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧ T.parent (C.point (p ++ [s])).1 = (C.point p).1 := by
  have h := C.edge p s a b hp hq
  split_ifs at h
  · exact (hne (congrArg Prod.fst h)).elim
  · rcases h.2 with same | ⟨htop, _, hparent⟩
    · exact (hne same.symm).elim
    · exact ⟨htop, hparent⟩

private theorem contractionAncestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (suffix : List FieldStep) {d : ℕ}
    (hvalid : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have climb : ∃ h, ascend T (C.point (p ++ suffix)).1 h = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp only [List.append_nil, ascend]⟩
    | append_singleton suffix s ih =>
      rw [← List.append_assoc] at hvalid ⊢
      obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ suffix) [s] hvalid
      obtain ⟨h, hh⟩ := ih ha
      by_cases heq : (C.point ((p ++ suffix) ++ [s])).1 = (C.point (p ++ suffix)).1
      · exact ⟨h, heq.symm ▸ hh⟩
      · have hpar := (contractionIndexStep C (p ++ suffix) s ha hvalid heq).2
        exact ⟨h+1, (ascentFromParent T _ h).symm.trans (hpar.symm ▸ hh)⟩
  obtain ⟨h, hh⟩ := climb
  by_cases hv : h ≤ v
  · exact ⟨h, hv, hh⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (MarkedSkeleton.ascend_eq_root T _ _ hi).trans
    ((MarkedSkeleton.ascend_eq_root T _ _ (hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge hv)))).symm.trans hh)⟩

private theorem contractionParentPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) :
    ∃ q j, q <+: p ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = (T.parent (C.point p).1, T.level (T.parent (C.point p).1)) := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    have depthAtRoot {n : ℕ} (tree : FiniteTerminalGenealogy n) :
        fieldNodeDepth tree [] = some n := by cases tree <;> rfl
    exact ⟨[], G.depth, List.nil_prefix, depthAtRoot G.tree, by rw [C.root, T.rootParent, T.rootLevel]⟩
  | append_singleton p s ih =>
    obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree p [s] hp
    by_cases heq : (C.point (p ++ [s])).1 = (C.point p).1
    · obtain ⟨q, j, hpre, hq, hpoint⟩ := ih ha
      exact ⟨q, j, hpre.trans (List.prefix_append _ _), hq, by rw [heq]; exact hpoint⟩
    · obtain ⟨htop, hpar⟩ := contractionIndexStep C p s ha hp heq
      exact ⟨p, a, List.prefix_append _ _, ha, by rw [hpar]; exact Prod.ext rfl htop⟩

private theorem contractedVertexPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin k) (a : Fin (v+1)) (ha : onAncestry T a (T.terminal i)) :
    ∃ p j, p <+: terminalNode G.tree (G.labels i) ∧ fieldNodeDepth G.tree p = some j ∧
      C.point p = (a, T.level a) := by
  obtain ⟨h, hv, rh⟩ := ha
  rw [← rh]
  clear rh a hv
  induction h with
  | zero =>
    refine ⟨_, 0, List.prefix_refl _, Marked.fieldNodeDepth_terminalNode _ _, ?_⟩
    rw [C.terminals, ascend, T.ends]
  | succ h ih =>
    obtain ⟨p, j, hpre, hp, hpoint⟩ := ih
    obtain ⟨q, d, hqpre, hq, hqpoint⟩ := contractionParentPrefix C p hp
    exact ⟨q, d, hqpre.trans hpre, hq, by simpa only [hpoint, ascend] using hqpoint⟩

private theorem nativePrefixLevel {k : ℕ} (G : OriginalTree k) {p q : List FieldStep} {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree q = some b)
    (hpre : p <+: q) : G.level a ≤ G.level b := by
  obtain ⟨suffix, rfl⟩ := hpre
  obtain ⟨d, hd, hba⟩ := Marked.fieldNodeDepth_prefix G.tree p suffix hq
  have hda := Option.some.inj (hd.symm.trans hp)
  exact G.schedule.1 (hda ▸ hba)

private theorem sameOriginalTerminal_of_contraction : SameOriginalTerminalStatement := by
  intro v k T G hOriginal i j
  obtain ⟨C⟩ := hOriginal
  let d := observationCommonLevel G.tree (G.labels i) (G.labels j)
  obtain ⟨p, hp, hpi, hpj, hLast⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  change fieldNodeDepth G.tree p = some d at hp
  have ancestorLevel_le_nativeMeet (a : Fin (v+1)) (hi : onAncestry T a (T.terminal i))
      (hj : onAncestry T a (T.terminal j)) : T.level a ≤ G.level d := by
    obtain ⟨u, du, hui, hu, huC⟩ := contractedVertexPrefix C i a hi
    obtain ⟨w, dw, hwj, hw, hwC⟩ := contractedVertexPrefix C j a hj
    obtain ⟨q, s, t, e, hqu, hqw, hq, hEqual, _⟩ := C.zeroOnly u w du dw hu hw (huC.trans hwC.symm)
    have hlevel : G.level e = T.level a :=
      hEqual.trans ((C.location u du hu).2.symm.trans (congrArg Prod.snd huC))
    rw [← hlevel]
    exact nativePrefixLevel G hq hp (hLast q (List.IsPrefix.trans ⟨s, hqu.symm⟩ hui)
      (List.IsPrefix.trans ⟨t, hqw.symm⟩ hwj))
  have ascendSelf (a : Fin (v+1)) : onAncestry T a a := ⟨0, Nat.zero_le _, rfl⟩
  have meetPoint_ancestor (l : Fin k) (hl : p <+: terminalNode G.tree (G.labels l)) :
      onAncestry T (C.point p).1 (T.terminal l) := by
    obtain ⟨s, hs⟩ := hl
    have hvalid := Marked.fieldNodeDepth_terminalNode G.tree (G.labels l)
    have hancestry := contractionAncestry C p s (hs.symm ▸ hvalid)
    rwa [hs, C.terminals] at hancestry
  have levelBound : G.level d ≤ T.level (C.point p).1 := by
    rw [← (C.location p d hp).2]
    exact (C.location p d hp).1.elim Eq.le (fun h => h.2.le)
  have terminalLevel (a : Fin k) (hi : onAncestry T (T.terminal a) (T.terminal i))
      (hj : onAncestry T (T.terminal a) (T.terminal j)) : G.level d = 1 := by
    have h := ancestorLevel_le_nativeMeet (T.terminal a) hi hj
    rw [T.ends] at h
    exact le_antisymm (G.level d).property.2 h
  change G.level d = addressMeet T (T.terminal i, 1) (T.terminal j, 1)
  by_cases heq : T.terminal i = T.terminal j
  · simpa only [addressMeet, heq, ite_true, min_self] using
      terminalLevel i (ascendSelf _) (heq.symm ▸ ascendSelf (T.terminal j))
  by_cases hij : onAncestry T (T.terminal i) (T.terminal j)
  · simpa only [addressMeet, heq, hij, ite_false, ite_true] using
      terminalLevel i (ascendSelf _) hij
  by_cases hji : onAncestry T (T.terminal j) (T.terminal i)
  · simpa only [addressMeet, heq, hij, hji, ite_false, ite_true] using
      terminalLevel j hji (ascendSelf _)
  let levels : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧ onAncestry T a (T.terminal j) ∧
    r = (T.level a : ℝ)}
  have hwitness : (T.level (C.point p).1 : ℝ) ∈ levels := ⟨_, meetPoint_ancestor i hpi, meetPoint_ancestor j hpj, rfl⟩
  have hub : ∀ r ∈ levels, r ≤ (G.level d : ℝ) := by
    rintro r ⟨a, hi, hj, rfl⟩
    exact ancestorLevel_le_nativeMeet a hi hj
  have hBounds : BddAbove levels := ⟨(G.level d : ℝ), hub⟩
  have hsup : sSup levels = (G.level d : ℝ) :=
    le_antisymm (csSup_le ⟨_, hwitness⟩ hub)
      ((show (G.level d : ℝ) ≤ T.level (C.point p).1 from levelBound).trans
        (le_csSup hBounds hwitness))
  simp only [addressMeet, heq, hij, hji, ite_false]
  change G.level d = projIcc 0 1 _ (sSup levels)
  rw [hsup, projIcc_of_mem _ (G.level d).property]

private def vertexAddress {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : TreeAddress v := (i, T.level i)

private theorem vertexAddress_legal {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    legalAddress T (vertexAddress T i) := Or.inl rfl

private theorem legal_le_level {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) : a.2 ≤ T.level a.1 :=
  ha.elim le_of_eq (fun h => h.2.le)

private theorem parent_lt_legal {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) (hn : a.1 ≠ 0) : T.level (T.parent a.1) < a.2 :=
  ha.elim (fun h => h.symm ▸ (T.parentEarlier a.1 hn).2) And.left

private theorem level_ne_zero {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    (hi : i ≠ 0) : 0 < T.level i :=
  (T.level (T.parent i)).property.1.trans_lt (T.parentEarlier i hi).2

private theorem ascend_add {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (a b : ℕ) : ascend T i (a+b) = ascend T (ascend T i a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

private theorem ascend_zero {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ) :
    ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih, T.rootParent]

private theorem ascend_eq_zero {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ)
    (i : Fin (v+1)) (hi : i.val ≤ n) : ascend T i n = 0 := by
  induction n generalizing i with
  | zero =>
      suffices i = 0 by simpa [ascend]
      exact Fin.ext (Nat.eq_zero_of_le_zero hi)
  | succ n ih =>
      by_cases h : i = 0
      · subst i
        exact ascend_zero T _
      · rw [show n + 1 = 1 + n by omega, ascend_add]
        exact ih (T.parent i) (by have := (T.parentEarlier i h).1; omega)

private theorem ancestry_iff {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)} :
    onAncestry T i j ↔ ∃ n, ascend T j n = i := by
  constructor
  · rintro ⟨n, _, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    by_cases h : n ≤ v
    · exact ⟨n, h, hn⟩
    · have hz := ascend_eq_zero T n j (by omega)
      exact ⟨v, le_rfl, (ascend_eq_zero T v j (by omega)).trans (hz.symm.trans hn)⟩

private theorem ancestry_root {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T 0 i :=
  ⟨v, le_rfl, ascend_eq_zero T v i (by omega)⟩

private theorem ancestry_refl {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T i i := ⟨0, Nat.zero_le _, rfl⟩

private theorem ancestry_trans {v k : ℕ} {T : MarkedSkeleton v k} {i j m : Fin (v+1)}
    (hij : onAncestry T i j) (hjm : onAncestry T j m) : onAncestry T i m := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp hij
  obtain ⟨o, ho⟩ := ancestry_iff.mp hjm
  exact ancestry_iff.mpr ⟨o+n, by rw [ascend_add, ho, hn]⟩

private theorem ancestry_parent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T (T.parent i) i := ancestry_iff.mpr ⟨1, rfl⟩

private theorem ancestry_to_parent {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) (hne : i ≠ j) : onAncestry T i (T.parent j) := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp h
  cases n with
  | zero => exact (hne hn.symm).elim
  | succ n =>
      rw [show n + 1 = 1 + n by omega, ascend_add] at hn
      exact ancestry_iff.mpr ⟨n, hn⟩

private theorem ascend_level_le {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (n : ℕ) : T.level (ascend T i n) ≤ T.level i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      change T.level (T.parent (ascend T i n)) ≤ T.level i
      by_cases h : ascend T i n = 0
      · rw [h, T.rootParent, T.rootLevel]
        exact (T.level i).property.1
      · exact ((T.parentEarlier _ h).2).le.trans ih

private theorem ancestry_level_le {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) : T.level i ≤ T.level j := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp h
  rw [← hn]
  exact ascend_level_le T j n

private theorem ancestry_level_lt {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) (hne : i ≠ j) : T.level i < T.level j := by
  have hj : j ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := ancestry_iff.mp h
    exact hne (hn.symm.trans (ascend_zero T n))
  exact (ancestry_level_le (ancestry_to_parent h hne)).trans_lt (T.parentEarlier j hj).2

private theorem ancestry_comparable {v k : ℕ} {T : MarkedSkeleton v k}
    {i j m : Fin (v+1)} (hi : onAncestry T i m) (hj : onAncestry T j m) :
    onAncestry T i j ∨ onAncestry T j i := by
  obtain ⟨n, rfl⟩ := ancestry_iff.mp hi
  obtain ⟨o, rfl⟩ := ancestry_iff.mp hj
  rcases le_total n o with h | h
  · right
    exact ancestry_iff.mpr ⟨o-n, by rw [← ascend_add, Nat.add_sub_of_le h]⟩
  · left
    exact ancestry_iff.mpr ⟨n-o, by rw [← ascend_add, Nat.add_sub_of_le h]⟩

private theorem legal_lt_of_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (h : onAncestry T a.1 b.1) (hne : a.1 ≠ b.1) : a.2 < b.2 := by
  have hp := ancestry_to_parent h hne
  have hb0 : b.1 ≠ 0 := by
    intro h0
    have hh := ancestry_level_lt h hne
    rw [h0, T.rootLevel] at hh
    exact (not_lt_of_ge (T.level a.1).property.1) hh
  exact (legal_le_level ha).trans_lt ((ancestry_level_le hp).trans_lt (parent_lt_legal hb hb0))

private theorem meet_eq_left {v k : ℕ} {T : MarkedSkeleton v k} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b) :
    addressMeet T a b = a.2 ↔ onAncestry T a.1 b.1 ∧ a.2 ≤ b.2 := by
  by_cases he : a.1 = b.1
  · simp [addressMeet, he, ancestry_refl]
  by_cases hab : onAncestry T a.1 b.1
  · simp [addressMeet, he, hab, (legal_lt_of_ancestry ha hb hab he).le]
  by_cases hba : onAncestry T b.1 a.1
  · simp [addressMeet, he, hab, hba, ne_of_lt (legal_lt_of_ancestry hb ha hba (Ne.symm he))]
  let S : Set ℝ := {r | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)}
  have hS : S.Nonempty := ⟨(T.level 0 : ℝ), 0, ancestry_root T _, ancestry_root T _, rfl⟩
  have ha0 : a.1 ≠ 0 := fun e => hab (e ▸ ancestry_root T b.1)
  have hbound : ∀ x ∈ S, x ≤ (T.level (T.parent a.1) : ℝ) := by
    rintro x ⟨i, hi, hj, rfl⟩
    exact ancestry_level_le (ancestry_to_parent hi (fun e => hab (e ▸ hj)))
  have hsup := csSup_le hS hbound
  have hnonneg : 0 ≤ sSup S := by
    have hroot : (T.level 0 : ℝ) ∈ S := ⟨0, ancestry_root T _, ancestry_root T _, rfl⟩
    have h := le_csSup ⟨_, hbound⟩ hroot
    rw [T.rootLevel] at h
    exact h
  have hmem : sSup S ∈ Icc (0 : ℝ) 1 :=
    ⟨hnonneg, hsup.trans (T.level (T.parent a.1)).property.2⟩
  have hlt : addressMeet T a b < a.2 := by
    simp only [addressMeet, ite_eq_right he, ite_eq_right hab, ite_eq_right hba]
    change projIcc 0 1 _ (sSup S) < a.2
    rw [projIcc_of_mem _ hmem]
    exact hsup.trans_lt (parent_lt_legal ha ha0)
  simp [hab, hlt.ne]

private theorem keep_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i : Fin (H.vertices+1)) :
    J.skeleton.level (K.vertex i) = H.skeleton.level i := by
  have h := K.same_time (vertexAddress H.skeleton i) (vertexAddress_legal _ _)
  rw [show K.point (vertexAddress H.skeleton i) = vertexAddress J.skeleton (K.vertex i)
      from K.keep_vertex i] at h
  exact h

private theorem keep_root {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) : K.vertex 0 = 0 := by
  by_contra h
  exact (ne_of_gt (level_ne_zero h)) ((keep_level K 0).trans H.skeleton.rootLevel)

private theorem located_time {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hl : Located U a i) :
    U.after.skeleton.level i = a.2 := by
  have h := U.keep.same_time a ha
  unfold Located at hl
  rw [hl] at h
  exact h

private theorem terminal_descendant {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) : ∃ a, onAncestry T i (T.terminal a) := by
  have walk (n : ℕ) : ∀ j : Fin (v + 1), v - j.val = n →
      ∃ a, onAncestry T j (T.terminal a) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      obtain hTop | hBelow := eq_or_lt_of_le (show (T.level j : ℝ) ≤ 1 from (T.level j).2.2)
      · obtain ⟨a, ha⟩ := T.occupied j (Subtype.ext hTop)
        exact ⟨a, 0, Nat.zero_le _, ha⟩
      · obtain ⟨child, hChild, hParent⟩ := T.continues j hBelow
        have hLater : j.val < child.val := hParent ▸ (T.parentEarlier child hChild).1
        obtain ⟨a, depth, hDepth, hAscend⟩ := ih (v - child.val) (by omega) child rfl
        have hBound := T.ascend_val_le (T.terminal a) depth
        rw [hAscend] at hBound
        have hNonzero : child.val ≠ 0 := fun h => hChild (Fin.ext h)
        exact ⟨a, depth + 1, by omega, by rw [ascend, hAscend, hParent]⟩
  exact walk (v - i.val) i rfl

private theorem appendMeet (meets : SameOriginalTerminalStatement) {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) (a b : Fin k) :
    pairMeet A.after.original (A.keep.spin a, A.keep.spin b) = pairMeet H.original (a,b) := by
  have hA := meets _ _ A.after.skeleton A.after.original
    ⟨A.after.contraction⟩ (A.keep.spin a) (A.keep.spin b)
  have hH := meets _ _ H.skeleton H.original ⟨H.contraction⟩ a b
  change pairMeet A.after.original (A.keep.spin a, A.keep.spin b) = _ at hA
  change pairMeet H.original (a,b) = _ at hH
  rw [hA, hH]
  have law (j : Fin k) : A.keep.point (H.skeleton.terminal j, 1) =
      (A.after.skeleton.terminal (A.keep.spin j), 1) := by
    have e := A.keep.keep_vertex (H.skeleton.terminal j)
    rwa [A.keep.terminals, H.skeleton.ends, A.after.skeleton.ends] at e
  have legal (j : Fin k) : legalAddress H.skeleton (H.skeleton.terminal j, 1) :=
    Or.inl (H.skeleton.ends j).symm
  simpa only [law] using A.keep.ancestry (H.skeleton.terminal a, 1) (H.skeleton.terminal b, 1)
    (legal a) (legal b)

private theorem different_terminal_levels {v k : ℕ} (T : MarkedSkeleton v k)
    {i j : Fin k} (h : onAncestry T (T.terminal i) (T.terminal j)) :
    T.terminal i = T.terminal j := by
  by_contra hn
  have hlt := ancestry_level_lt h hn
  rw [T.ends, T.ends] at hlt
  exact (lt_irrefl _ hlt)

private theorem terminal_meet {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    ∃ c, onAncestry H.skeleton c (H.skeleton.terminal i) ∧
      onAncestry H.skeleton c (H.skeleton.terminal j) ∧
      pairMeet H.original (i,j) = H.skeleton.level c ∧
      ∀ a, onAncestry H.skeleton a (H.skeleton.terminal i) →
        onAncestry H.skeleton a (H.skeleton.terminal j) → H.skeleton.level a ≤ H.skeleton.level c := by
  let T := H.skeleton
  have hm := sameOriginalTerminal_of_contraction _ _ T H.original ⟨H.contraction⟩ i j
  change pairMeet H.original (i,j) = _ at hm
  by_cases he : T.terminal i = T.terminal j
  · refine ⟨T.terminal i, ancestry_refl _ _, he ▸ ancestry_refl _ _, ?_, fun a ha _ => ancestry_level_le ha⟩
    rw [hm, T.ends]
    simp [addressMeet, he]
  have hn₁ : ¬onAncestry T (T.terminal i) (T.terminal j) :=
    fun h => he (different_terminal_levels T h)
  have hn₂ : ¬onAncestry T (T.terminal j) (T.terminal i) :=
    fun h => he (different_terminal_levels T h).symm
  let s := Finset.univ.filter (fun c => onAncestry T c (T.terminal i) ∧
    onAncestry T c (T.terminal j))
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ancestry_root _ _, ancestry_root _ _⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup' hs T.level
  obtain ⟨_, hci, hcj⟩ := Finset.mem_filter.mp hc
  have hup (u : Fin (H.vertices + 1)) (hi : onAncestry T u (T.terminal i))
      (hj : onAncestry T u (T.terminal j)) : T.level u ≤ T.level c :=
    hmax ▸ Finset.le_sup' T.level (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩)
  refine ⟨c, hci, hcj, ?_, hup⟩
  rw [hm, addressMeet]
  simp only [he, hn₁, hn₂, ite_false]
  let S : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧
    onAncestry T a (T.terminal j) ∧ r = (T.level a : ℝ)}
  have hmem : (T.level c : ℝ) ∈ S := ⟨c, hci, hcj, rfl⟩
  have hub : ∀ r ∈ S, r ≤ (T.level c : ℝ) := by
    rintro _ ⟨a, hai, haj, rfl⟩
    exact hup a hai haj
  change projIcc 0 1 _ (sSup S) = T.level c
  rw [le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem),
    projIcc_of_mem _ (T.level c).property]

private theorem meet_at_one {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    pairMeet H.original (i,j) = 1 ↔ H.skeleton.terminal i = H.skeleton.terminal j := by
  obtain ⟨c, hi, hj, e, hm⟩ := terminal_meet H i j
  constructor
  · intro h
    have hc : H.skeleton.level c = 1 := e.symm.trans h
    have ei : c = H.skeleton.terminal i := by
      by_contra hn
      have hh := ancestry_level_lt hi hn
      rw [hc, H.skeleton.ends] at hh
      exact (lt_irrefl _ hh)
    exact different_terminal_levels H.skeleton (ei ▸ hj)
  · intro h
    rw [e]
    exact le_antisymm (H.skeleton.level c).2.2
      ((H.skeleton.ends i).symm ▸ hm _ (ancestry_refl _ _) (h ▸ ancestry_refl _ _))

private theorem first_child {v k : ℕ} {T : MarkedSkeleton v k} {a b : Fin (v+1)}
    (hab : onAncestry T a b) (hne : a ≠ b) :
    ∃ j, j ≠ 0 ∧ T.parent j = a ∧ onAncestry T j b := by
  obtain ⟨n, hn⟩ := ancestry_iff.1 hab
  induction n with
  | zero => exact (hne hn.symm).elim
  | succ n ih =>
    by_cases h : ascend T b n = a
    · exact ih h
    · have hj : ascend T b n ≠ 0 := by
        intro he
        change T.parent (ascend T b n) = a at hn
        rw [he, T.rootParent] at hn
        exact h (he.trans hn)
      exact ⟨_, hj, hn, ancestry_iff.2 ⟨n, rfl⟩⟩

private theorem child_unique {v k : ℕ} {T : MarkedSkeleton v k} {a b w : Fin (v+1)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : T.parent a = T.parent b)
    (haw : onAncestry T a w) (hbw : onAncestry T b w) : a = b := by
  by_contra hn
  rcases ancestry_comparable haw hbw with h | h
  · have hle := ancestry_level_le (ancestry_to_parent h hn)
    rw [← hp] at hle
    exact (T.parentEarlier a ha).2.not_ge hle
  · have hle := ancestry_level_le (ancestry_to_parent h (Ne.symm hn))
    rw [hp] at hle
    exact (T.parentEarlier b hb).2.not_ge hle

private theorem terminal_ne_root {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin k) :
    T.terminal i ≠ 0 := by
  intro h
  have hh := T.ends i
  rw [h, T.rootLevel] at hh
  exact zero_ne_one hh

private theorem shared_stem {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (h : ∀ i j, i ≠ j → pairMeet H.original (i,j) ≠ 0) :
    ∃ c, c ≠ 0 ∧ H.skeleton.parent c = 0 ∧
      ∀ i, onAncestry H.skeleton c (H.skeleton.terminal i) := by
  let T := H.skeleton
  let i₀ : Fin k := ⟨0,hk⟩
  obtain ⟨c, hc, hcp, hci⟩ :=
    first_child (ancestry_root T (T.terminal i₀)) (terminal_ne_root T i₀).symm
  refine ⟨c, hc, hcp, fun i => ?_⟩
  by_cases he : i = i₀
  · exact he.symm ▸ hci
  · obtain ⟨a, ha, hb, htime, _⟩ := terminal_meet H i₀ i
    have ha0 : a ≠ 0 := fun e => h i₀ i (Ne.symm he) (htime.trans (e ▸ T.rootLevel))
    obtain ⟨d, hd, hdp, hda⟩ := first_child (ancestry_root T a) ha0.symm
    have e := child_unique hc hd (hcp.trans hdp.symm) hci (ancestry_trans hda ha)
    exact e.symm ▸ ancestry_trans hda hb

private theorem degree_root_le_one {k : ℕ} {H : HistoryTree k} {c : Fin (H.vertices+1)}
    (hc : c ≠ 0) (hst : ∀ i, onAncestry H.skeleton c (H.skeleton.terminal i)) :
    outgoingCount H.skeleton 0 ≤ 1 := by
  let T := H.skeleton
  obtain ⟨r, hr, hrp, hrc⟩ := first_child (ancestry_root T c) hc.symm
  have hchild (a : Fin (H.vertices+1)) (ha : a ≠ 0) (hap : T.parent a = 0) : a = r := by
    obtain ⟨i, hi⟩ := terminal_descendant T a
    exact child_unique ha hr (hap.trans hrp.symm) hi (ancestry_trans hrc (hst i))
  have e : Finset.univ.filter (fun i : Fin k => T.terminal i = 0) = ∅ := by
    ext i
    simp [terminal_ne_root]
  unfold outgoingCount
  rw [e, Finset.card_empty, Nat.add_zero]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact (hchild x hx'.1 hx'.2).trans (hchild y hy'.1 hy'.2).symm

end Contracted

open Contracted

private def Paid (D : Trial) (budget : ℝ) (z : Level) : Prop :=
  z ∈ freeSupport D ∧ z ≠ 1 ∧ fourthCharge D z ≤ budget

private theorem Paid.mono {D : Trial} {x y : ℝ} {z : Level}
    (h : Paid D x z) (hle : x ≤ y) : Paid D y z :=
  ⟨h.1, h.2.1, h.2.2.trans hle⟩

private structure Priced (D : Trial) (budget : ℝ) {k : ℕ} (H : HistoryTree k) : Prop where
  terminal : Function.Injective H.skeleton.terminal
  interior : ∀ i, i ≠ 0 → H.skeleton.level i ≠ 1 → Paid D budget (H.skeleton.level i)
  root : Paid D budget 0 ∨ ∃ c, c ≠ 0 ∧ H.skeleton.parent c = 0 ∧
    ∀ i, onAncestry H.skeleton c (H.skeleton.terminal i)

private theorem Priced.mono {D : Trial} {x y : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : Priced D x H) (hle : x ≤ y) : Priced D y H :=
  ⟨h.terminal, fun i hi ht => (h.interior i hi ht).mono hle,
    h.root.imp (fun hp => hp.mono hle) id⟩

private theorem Priced.pair {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : Priced D budget H) (i j : Fin k) (hne : i ≠ j) :
    Paid D budget (pairMeet H.original (i,j)) := by
  obtain ⟨c, hi, hj, e, hm⟩ := terminal_meet H i j
  have htop : pairMeet H.original (i,j) ≠ 1 :=
    fun ht => hne (h.terminal ((meet_at_one H i j).mp ht))
  rw [e] at htop ⊢
  by_cases hc : c = 0
  · rw [hc, H.skeleton.rootLevel]
    rcases h.root with hp | ⟨r, hr, _, hri⟩
    · exact hp
    · have hj := hm r (hri i) (hri j)
      rw [hc, H.skeleton.rootLevel] at hj
      exact ((level_ne_zero hr).not_ge hj).elim
  · exact h.interior c hc htop

private theorem priced_structural {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : Priced D budget H) {i : Fin (H.vertices+1)}
    (hi : 1 < outgoingCount H.skeleton i) : Paid D budget (H.skeleton.level i) := by
  let T := H.skeleton
  by_cases htop : T.level i = 1
  · have noChild : Finset.univ.filter
        (fun j : Fin (H.vertices+1) => j ≠ 0 ∧ T.parent j = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hn, hp⟩ := (Finset.mem_filter.mp hj).2
      have he := (T.parentEarlier j hn).2
      rw [hp, htop] at he
      exact he.not_ge (T.level j).property.2
    have oneDraw : (Finset.univ.filter (fun j : Fin k => T.terminal j = i)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact h.terminal ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    unfold outgoingCount at hi
    rw [noChild, Finset.card_empty, Nat.zero_add] at hi
    exact (hi.not_ge oneDraw).elim
  by_cases h0 : i = 0
  · subst i
    rw [T.rootLevel]
    exact h.root.elim id (fun ⟨c, hc, _, hall⟩ => (hi.not_ge (degree_root_le_one hc hall)).elim)
  · exact h.interior i h0 htop

private theorem geometry_arity {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (addresses : List (TreeAddress H.vertices)) (extra : List (Fin (B.after.vertices + 1)))
    (h : OnlyAppendVertices B addresses extra) :
    B.after.vertices + 1 ≤ H.vertices + 1 + addresses.length + extra.length := by
  let f : Fin (H.vertices + 1) ⊕ Fin addresses.length ⊕ Fin extra.length →
      Fin (B.after.vertices + 1) :=
    Sum.elim B.keep.vertex (Sum.elim (fun j => (B.keep.point (addresses.get j)).1)
      fun j => extra.get j)
  have hf : Function.Surjective f := by
    intro i
    rcases h i with ⟨j, rfl⟩ | ⟨a, ha, ea⟩ | hi
    · exact ⟨.inl j, rfl⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨.inr (.inl j), congrArg Prod.fst ea⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      exact ⟨.inr (.inr j), rfl⟩
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using Fintype.card_le_of_surjective f hf

private theorem small_positive_cut {v : ℕ} (s : List (TreeAddress v)) {x : Level}
    (hx : 0 < x) (hs : ∀ a ∈ s, 0 < a.2) :
    ∃ r : Level, 0 < r ∧ r ≤ x ∧ ∀ a ∈ s, r ≤ a.2 := by
  induction s with
  | nil => exact ⟨x, hx, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨r, hr, hxr, hsr⟩ := ih (fun b hb => hs b (by simp [hb]))
    refine ⟨min a.2 r, lt_min (hs a (by simp)) hr, (min_le_right _ _).trans hxr, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hsr b hb)

private theorem keep_priced {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (old : Priced D budget H)
    (addresses : List (TreeAddress H.vertices)) (extra : List (Fin (B.after.vertices + 1)))
    (honly : OnlyAppendVertices B addresses extra)
    (haddr : ∀ a ∈ addresses, legalAddress H.skeleton a ∧ Paid D budget a.2)
    (hextra : ∀ i ∈ extra, B.after.skeleton.level i ≠ 1 → Paid D budget (B.after.skeleton.level i))
    (hterm : Function.Injective B.after.skeleton.terminal)
    (htrace : ∀ i, (∃ j, B.keep.spin j = i) ∨ ∃ a ∈ addresses,
      onAncestry B.after.skeleton (B.keep.point a).1 (B.after.skeleton.terminal i)) :
    Priced D budget B.after := by
  refine ⟨hterm, ?_, ?_⟩
  · intro i hi ht
    rcases honly i with ⟨j, rfl⟩ | ⟨a, ha, hloc⟩ | he
    · rw [keep_level B.keep] at ht ⊢
      exact old.interior j (fun eq => hi (eq ▸ keep_root B.keep)) ht
    · rw [located_time (haddr a ha).1 hloc]
      exact (haddr a ha).2
    · exact hextra i he ht
  by_cases hpaid : Paid D budget 0
  · exact Or.inl hpaid
  have hpositive (a : TreeAddress H.vertices) (ha : a ∈ addresses) : 0 < a.2 :=
    lt_of_le_of_ne a.2.property.1 (fun e => hpaid (e ▸ (haddr a ha).2))
  obtain ⟨c, hc, hcp, hall⟩ := old.root.resolve_left hpaid
  let T := H.skeleton
  let S := B.after.skeleton
  obtain ⟨r, hr, hrc, hra⟩ := small_positive_cut addresses (level_ne_zero hc) hpositive
  let origin : TreeAddress H.vertices := (c,r)
  have hOrigin : legalAddress T origin := by
    rcases eq_or_lt_of_le hrc with e | e
    · exact Or.inl e
    · right
      change T.level (T.parent c) < r ∧ r < T.level c
      rw [hcp, T.rootLevel]
      exact ⟨hr, e⟩
  have hroot (a : TreeAddress H.vertices) (ha : legalAddress T a) (ha0 : 0 < a.2) :
      onAncestry T c a.1 := by
    obtain ⟨j, hj⟩ := terminal_descendant T a.1
    rcases ancestry_comparable (hall j) hj with h | h
    · exact h
    by_cases he : a.1 = c
    · exact he.symm ▸ ancestry_refl T c
    · have ht := ancestry_to_parent h he
      rw [hcp] at ht
      have hl := ancestry_level_le ht
      rw [T.rootLevel] at hl
      exact (ha0.not_ge ((legal_le_level ha).trans hl)).elim
  have reaches (a : TreeAddress H.vertices) (ha : legalAddress T a)
      (hp : onAncestry T c a.1) (ht : r ≤ a.2) :
      onAncestry S (B.keep.point origin).1 (B.keep.point a).1 := by
    have hmeet := (meet_eq_left hOrigin ha).2 ⟨hp, ht⟩
    have hmove := B.keep.ancestry origin a hOrigin ha
    rw [hmeet, ← B.keep.same_time origin hOrigin] at hmove
    exact ((meet_eq_left (B.keep.legality _ hOrigin) (B.keep.legality _ ha)).1 hmove).1
  have newPositive : (B.keep.point origin).1 ≠ 0 := by
    have ht := legal_le_level (B.keep.legality origin hOrigin)
    rw [B.keep.same_time origin hOrigin] at ht
    intro he
    rw [he, S.rootLevel] at ht
    exact hr.not_ge ht
  have allNew (i : Fin B.arity) : onAncestry S (B.keep.point origin).1 (S.terminal i) := by
    rcases htrace i with ⟨j, rfl⟩ | ⟨a, ha, hanc⟩
    · let a : TreeAddress H.vertices := (T.terminal j, 1)
      have e : B.keep.point a = (S.terminal (B.keep.spin j), 1) := by
        have h := B.keep.keep_vertex (T.terminal j)
        rwa [B.keep.terminals, T.ends, S.ends] at h
      have reach := reaches a (Or.inl (T.ends j).symm) (hall j) r.property.2
      simpa only [e] using reach
    · exact ancestry_trans (reaches a (haddr a ha).1
        (hroot a (haddr a ha).1 (hpositive a ha)) (hra a ha)) hanc
  obtain ⟨d, hd, hdp, hda⟩ := first_child (ancestry_root S _) newPositive.symm
  exact Or.inr ⟨d, hd, hdp, fun i => ancestry_trans hda (allNew i)⟩

private theorem fresh_terminal_data {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {v : Fin (B.after.vertices+1)} {i : Fin B.arity}
    (hf : FreshExit B v i) (ht : B.after.skeleton.level v ≠ 1) :
    OutsideOld B (B.after.skeleton.terminal i) ∧
      onAncestry B.after.skeleton v (B.after.skeleton.terminal i) := by
  have hh := hf.2
  dsimp only at hh
  rw [ite_eq_right ht] at hh
  exact ⟨hh.2.2, hh.2.1 ▸ ancestry_parent B.after.skeleton _⟩

private theorem terminal_injective_of_exits {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hold : Function.Injective H.skeleton.terminal)
    (houtside : ∀ i, (¬∃ j, B.keep.spin j = i) → OutsideOld B (B.after.skeleton.terminal i))
    (hnew : (¬∃ j, B.keep.spin j = B.first) → (¬∃ j, B.keep.spin j = B.second) →
      B.after.skeleton.terminal B.first ≠ B.after.skeleton.terminal B.second) :
    Function.Injective B.after.skeleton.terminal := by
  have mixed {i : Fin B.arity} {j : Fin k} (hi : ¬∃ j, B.keep.spin j = i) :
      B.after.skeleton.terminal i ≠ B.after.skeleton.terminal (B.keep.spin j) := by
    intro he
    apply houtside i hi (vertexAddress H.skeleton (H.skeleton.terminal j))
      (vertexAddress_legal _ _)
    rw [he, ← B.keep.terminals]
    exact B.keep.keep_vertex _
  intro i j hij
  by_cases hi : ∃ d, B.keep.spin d = i <;> by_cases hj : ∃ d, B.keep.spin d = j
  · obtain ⟨a,rfl⟩ := hi
    obtain ⟨b,rfl⟩ := hj
    rw [← B.keep.terminals, ← B.keep.terminals] at hij
    have hkey := congrArg B.after.vertexKey hij
    rw [B.keep.vertex_key, B.keep.vertex_key] at hkey
    exact congrArg B.keep.spin (hold (H.vertexKeyInjective hkey))
  · obtain ⟨a,rfl⟩ := hi
    exact (mixed hj hij.symm).elim
  · obtain ⟨b,rfl⟩ := hj
    exact (mixed hi hij).elim
  · rcases (B.exhaustive i).resolve_left hi with rfl | rfl <;>
      rcases (B.exhaustive j).resolve_left hj with rfl | rfl
    · rfl
    · exact (hnew hi hj hij).elim
    · exact (hnew hj hi hij.symm).elim
    · rfl

private theorem legal_address_of_choice {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {a : AddressChoice v} (ha : legalChoice D T a) : legalAddress T (choiceAddress D T a) := by
  cases a with
  | inl i => exact Or.inl rfl
  | inr x => exact ha.2

private theorem priced_one_exit {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (old : Priced D budget H) (b : TreeAddress H.vertices)
    (hb : legalAddress H.skeleton b ∧ Paid D budget b.2) (v : Fin (B.after.vertices+1))
    (hv : Located B b v) {i : Fin k} (hfirst : B.first = B.keep.spin i)
    (hf : FreshExit B v B.second)
    (honly : OnlyAppendVertices B [b] [B.after.skeleton.terminal B.second]) :
    Priced D budget B.after ∧ B.after.vertices+1 ≤ H.vertices+1+4 := by
  have hv1 : B.after.skeleton.level v ≠ 1 := (located_time hb.1 hv).symm ▸ hb.2.2.1
  obtain ⟨ho, hanc⟩ := fresh_terminal_data hf hv1
  have ht := terminal_injective_of_exits B old.terminal (by
    intro j hj
    rcases (B.exhaustive j).resolve_left hj with rfl | rfl
    · exact (hj ⟨i, hfirst.symm⟩).elim
    · exact ho) (fun h _ => (h ⟨i, hfirst.symm⟩).elim)
  refine ⟨keep_priced B old [b] _ honly ?_ ?_ ht ?_, ?_⟩
  · intro a h
    rw [List.mem_singleton.mp h]
    exact hb
  · intro i hi hn
    rw [List.mem_singleton.mp hi] at hn
    exact (hn (B.after.skeleton.ends _)).elim
  · intro j
    rcases B.exhaustive j with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inl ⟨i, hfirst.symm⟩
    · exact Or.inr ⟨b, by simp, (congrArg Prod.fst hv).symm ▸ hanc⟩
  · have h := geometry_arity B [b] _ honly
    simp only [List.length_singleton] at h
    omega

private theorem priced_two_exits {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (old : Priced D budget H)
    (bs : List (TreeAddress H.vertices)) (extra : List (Fin (B.after.vertices+1)))
    (honly : OnlyAppendVertices B bs extra) (hsize : bs.length + extra.length ≤ 4)
    (haddr : ∀ a ∈ bs, legalAddress H.skeleton a ∧ Paid D budget a.2)
    (hextra : ∀ i ∈ extra, B.after.skeleton.level i ≠ 1 → Paid D budget (B.after.skeleton.level i))
    {v w : Fin (B.after.vertices+1)} (hv1 : B.after.skeleton.level v ≠ 1)
    (hw1 : B.after.skeleton.level w ≠ 1) (hf : FreshExit B v B.first) (hs : FreshExit B w B.second)
    (hd : DistinctExitFields B v w)
    (ha : ∃ a ∈ bs, onAncestry B.after.skeleton (B.keep.point a).1 v)
    (hb : ∃ a ∈ bs, onAncestry B.after.skeleton (B.keep.point a).1 w) :
    Priced D budget B.after ∧ B.after.vertices+1 ≤ H.vertices+1+4 := by
  obtain ⟨hfOut, hfAnc⟩ := fresh_terminal_data hf hv1
  obtain ⟨hsOut, hsAnc⟩ := fresh_terminal_data hs hw1
  have ht := terminal_injective_of_exits B old.terminal (by
    intro j hj
    rcases (B.exhaustive j).resolve_left hj with rfl | rfl
    · exact hfOut
    · exact hsOut) (fun _ _ e => hv1 (hd e).2)
  refine ⟨keep_priced B old bs _ honly haddr hextra ht ?_, ?_⟩
  · intro j
    rcases B.exhaustive j with h | rfl | rfl
    · exact Or.inl h
    · obtain ⟨a, ha, hanc⟩ := ha
      exact Or.inr ⟨a, ha, ancestry_trans hanc hfAnc⟩
    · obtain ⟨a, ha, hanc⟩ := hb
      exact Or.inr ⟨a, ha, ancestry_trans hanc hsAnc⟩
  · have h := geometry_arity B bs extra honly
    omega

private def withinAddresses {D : Trial} {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → List (TreeAddress H.vertices)
  | .oldPair _ _ _ => []
  | .oldFresh _ b | .same b | .branch b _ => [choiceAddress D H.skeleton b]
  | .separate b c => [choiceAddress D H.skeleton b, choiceAddress D H.skeleton c]

private theorem priced_within {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (old : Priced D budget H)
    (u : WithinMove H.vertices k)
    (haddr : ∀ a ∈ withinAddresses (D := D) H u, legalAddress H.skeleton a ∧ Paid D budget a.2)
    (hlegal : match u with
      | .oldPair _ _ _ => True
      | .oldFresh _ b | .same b | .branch b _ => legalChoice D H.skeleton b
      | .separate b c => legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c)
    (hfuture : match u with
      | .branch b w => w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w ∧
        Paid D budget (freeQuantile D w)
      | _ => True) :
    Priced D budget (u.apply A).after ∧ (u.apply A).after.vertices+1 ≤ H.vertices+1+4 := by
  cases u with
  | oldPair i j hij =>
    let B := A.oldPair i j hij
    obtain ⟨hf, hs, only, _⟩ := geo.1 i j hij
    have allOld (i : Fin B.arity) : ∃ j, B.keep.spin j = i := by
      rcases B.exhaustive i with h | rfl | rfl
      · exact h
      · exact ⟨_, hf.symm⟩
      · exact ⟨_, hs.symm⟩
    have ht := terminal_injective_of_exits B old.terminal (fun i hi => (hi (allOld i)).elim)
      (fun h _ => (h (allOld _)).elim)
    exact ⟨keep_priced B old [] [] only (by simp) (by simp) ht (fun i => Or.inl (allOld i)),
      (geometry_arity B [] [] only).trans (by simp)⟩
  | oldFresh i b =>
    obtain ⟨v, hv, hf, hs, hcov, _⟩ := geo.2.1 i b hlegal
    exact priced_one_exit _ old _ (haddr _ (by simp [withinAddresses])) v hv hf hs hcov
  | separate b c =>
    obtain ⟨v, w, hv, hw, hf, hs, hd, hcov, _⟩ := geo.2.2.1 b c hlegal.1 hlegal.2
    have hmem₁ : choiceAddress D H.skeleton b ∈ withinAddresses (D := D) H (.separate b c) := by
      simp [withinAddresses]
    have hmem₂ : choiceAddress D H.skeleton c ∈ withinAddresses (D := D) H (.separate b c) := by
      simp [withinAddresses]
    have pv := haddr _ hmem₁
    have pw := haddr _ hmem₂
    refine priced_two_exits (A.separate b c) old (withinAddresses (D := D) H (.separate b c))
      [(A.separate b c).after.skeleton.terminal (A.separate b c).first,
        (A.separate b c).after.skeleton.terminal (A.separate b c).second]
      hcov (by change 4 ≤ 4; exact le_rfl) haddr ?_
      ((located_time pv.1 hv).symm ▸ pv.2.2.1) ((located_time pw.1 hw).symm ▸ pw.2.2.1)
      hf hs hd ?_ ?_
    · intro i hi hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> exact (hne ((A.separate b c).after.skeleton.ends _)).elim
    · exact ⟨_, hmem₁, (congrArg Prod.fst hv).symm ▸ ancestry_refl _ _⟩
    · exact ⟨_, hmem₂, (congrArg Prod.fst hw).symm ▸ ancestry_refl _ _⟩
  | same b =>
    obtain ⟨v, hv, hf, hs, hd, hcov, _⟩ := geo.2.2.2.1 b hlegal
    have hmem : choiceAddress D H.skeleton b ∈ withinAddresses (D := D) H (.same b) := by
      simp [withinAddresses]
    have pv := haddr _ hmem
    have htop := (located_time pv.1 hv).symm ▸ pv.2.2.1
    have htrace : ∃ a ∈ withinAddresses (D := D) H (.same b),
        onAncestry (A.same b).after.skeleton ((A.same b).keep.point a).1 v :=
      ⟨_, hmem, (congrArg Prod.fst hv).symm ▸ ancestry_refl _ _⟩
    apply priced_two_exits _ old _ _ hcov (by simp) haddr _ htop htop hf hs hd htrace htrace
    intro i hi hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact (hne ((A.same b).after.skeleton.ends _)).elim
  | branch b w =>
    obtain ⟨v, z, hv, _, hz, _, hp, hf, hs, hd, hcov, _⟩ :=
      geo.2.2.2.2.1 b w hlegal hfuture.1 hfuture.2.1
    have hmem : choiceAddress D H.skeleton b ∈ withinAddresses (D := D) H (.branch b w) := by
      simp [withinAddresses]
    have htop := hz.symm ▸ hfuture.2.2.2.1
    have htrace : ∃ a ∈ withinAddresses (D := D) H (.branch b w),
        onAncestry (A.branch b w).after.skeleton ((A.branch b w).keep.point a).1 z :=
      ⟨_, hmem, (congrArg Prod.fst hv).symm ▸ hp ▸ ancestry_parent _ _⟩
    apply priced_two_exits _ old _ _ hcov (by simp) haddr _ htop htop hf hs hd htrace htrace
    intro i hi hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hz.symm ▸ hfuture.2.2
    · exact (hne ((A.branch b w).after.skeleton.ends _)).elim
    · exact (hne ((A.branch b w).after.skeleton.ends _)).elim

private theorem pairMeet_symm {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet H.original (j,i) := by
  obtain ⟨a, hai, haj, e, ha⟩ := terminal_meet H i j
  obtain ⟨b, hbj, hbi, e', hb⟩ := terminal_meet H j i
  rw [e, e']
  exact le_antisymm (hb a haj hai) (ha b hbi hbj)

private theorem priced_independent {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) (hpay : Paid D budget (freeQuantile D w)) :
    Priced D budget (A.independent w) ∧ (A.independent w).vertices+1 ≤ 4 := by
  let J := A.independent w
  let T := J.skeleton
  obtain ⟨z, hz, hm, only, _⟩ := geo.2.2.2.2.2 w hw
  have hm' : pairMeet J.original (0,1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ T J.original ⟨J.contraction⟩ 0 1).trans hm
  have allPairs (i j : Fin 2) (h : i ≠ j) :
      pairMeet J.original (i,j) = freeQuantile D w := by
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hm'
    · exact (pairMeet_symm J 1 0).trans hm'
    · exact (h rfl).elim
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j h
    by_contra hn
    exact hpay.2.1 ((allPairs i j hn).symm.trans ((meet_at_one J i j).mpr h))
  · intro i hi htop
    rcases (only i).resolve_left hi with rfl | rfl | rfl
    · exact hz.symm ▸ hpay
    · exact (htop (T.ends 0)).elim
    · exact (htop (T.ends 1)).elim
  · by_cases h : freeQuantile D w = 0
    · exact Or.inl (h ▸ hpay)
    · exact Or.inr (shared_stem J (by decide) (fun i j hij => (allPairs i j hij).trans_ne h))
  · let f : Fin 4 → Fin (J.vertices+1) := ![0,z,T.terminal 0,T.terminal 1]
    have surj : Function.Surjective f := by
      intro i
      rcases only i with rfl | rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    simpa using Fintype.card_le_of_surjective f surj

namespace TerminalMass

open QuantitativeFollowup QuantitativePaper

private theorem rank_mean (D : Trial) (μ : Profile D.s) :
    (∫ w, (parisiFreeQuantile μ.val D.s w : ℝ) ∂freeRanks D.s) =
      ∫ q : Level, (q : ℝ) ∂(μ.val : Measure Level) := by
  have hmap : (freeRanks D.s).map (parisiFreeQuantile μ.val D.s) =
      parisiFreeMeasure μ.val D.s := parisiFreeQuantile_printed_open_map μ.val D.s
  rw [← integral_map (parisiFreeQuantile_measurable μ.val D.s).aemeasurable
    measurable_subtype_coe.aestronglyMeasurable, hmap,
    ← root_add_parisiFreeMeasure μ.val D.s
      ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ μ.property]
  let : IsFiniteMeasure (parisiFreeMeasure μ.val D.s) := parisiFreeMeasure_finite μ.val D.s
  have hi : Integrable (fun q : Level => (q : ℝ)) (parisiFreeMeasure μ.val D.s) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure
    ((integrable_dirac (a := zeroOverlap) (f := fun q : Level => (q : ℝ)) (by simp)).smul_measure ENNReal.ofReal_ne_top) hi]
  simp [integral_smul_measure, zeroOverlap]

private theorem quantile_le_of_cdf_le {μ ν : Paper.ParisiMeasure} {u : ℝ}
    (h : ∀ (r : Level), Paper.parisiCDF μ r ≤ Paper.parisiCDF ν r) :
    parisiOverlapQuantile ν u ≤ parisiOverlapQuantile μ u := by
  exact (parisiQuantile_le_iff ν u _ (parisiQuantile_mem μ u)).2
    ((quantileLevel_le_parisiCDF_quantile μ u).trans (h (parisiOverlapQuantile μ u)))

set_option maxHeartbeats 700000 in
private theorem no_terminal_penalized (D : Trial) (C : ℝ → ℝ) (hpen : Penalized D C) :
    freeMeasure D {1} = 0 := by
  by_contra hzero
  let μ := D.profile.val
  have htime : oldTime D < 1 := sub_lt_self _ hpen.1
  let speed := fieldSpeed D.β D.ρ
  have hs : 0 < speed := mul_pos (sq_pos_of_pos D.positiveBeta) hpen.1
  let g := expectedSelfOverlap D
  have hg1 : g 1 < 1 :=
    vectorMeanOverlap_one_lt_one D.positiveSize μ D.β (oldTime D) D.s (oldTimeBound D)
  have hgn : 0 ≤ g 1 := (vectorMeanOverlap_nonneg_le_one μ D.β (oldTime D)
    D.s (oldTimeBound D) 1).1
  have hgm : Monotone g := vectorMeanOverlap_monotone μ D.β (oldTime D) D.s D.positiveBeta.ne' htime
  let e := (1 - g 1) / 4
  have he : 0 < e := by dsimp [e]; linarith
  let z : Level := ⟨1 - e, ⟨by dsimp [e]; linarith, by linarith⟩⟩
  let f (q : Level) := min q z
  have hf : Continuous f := continuous_id.min continuous_const
  let ν := μ.map f
  have hν : (ν : Measure Level) = (μ : Measure Level).map f :=
    ProbabilityMeasure.toMeasure_map _
  have hpre (r : ℝ) (hr : r < (z : ℝ)) :
      f ⁻¹' {q : Level | (q : ℝ) ≤ r} = {q : Level | (q : ℝ) ≤ r} := by
    ext q
    change min (q : ℝ) (z : ℝ) ≤ r ↔ (q : ℝ) ≤ r
    rw [min_le_iff, or_iff_left hr.not_ge]
  have hmeas (r : ℝ) : MeasurableSet {q : Level | (q : ℝ) ≤ r} :=
    measurable_subtype_coe measurableSet_Iic
  have hCDF (r : ℝ) (hr : r < (z : ℝ)) :
      Paper.parisiCDF ν r = Paper.parisiCDF μ r := by
    unfold Paper.parisiCDF
    rw [hν, Measure.map_apply hf.measurable (hmeas r), hpre r hr]
  have zpos : 0 < (z : ℝ) := by change 0 < 1 - e; dsimp [e]; linarith
  have hflo : ν ∈ scalarFloor D.s := by
    have hpreZero : f ⁻¹' {zeroOverlap} = {zeroOverlap} := by
      have e0 : {q : Level | (q : ℝ) ≤ 0} = {zeroOverlap} := by
        ext q
        refine ⟨fun h => Subtype.ext (le_antisymm h q.2.1), fun h => ?_⟩
        rw [Set.mem_singleton_iff.mp h]
        change (0 : ℝ) ≤ 0
        exact le_rfl
      rw [← e0]
      exact hpre _ zpos
    change ENNReal.ofReal D.s ≤ (ν : Measure Level) {zeroOverlap}
    rw [hν, Measure.map_apply hf.measurable (measurableSet_singleton _), hpreZero]
    exact D.profile.property
  have hdom (r : ℝ) : Paper.parisiCDF μ r ≤ Paper.parisiCDF ν r := by
    by_cases hh : r < (z : ℝ)
    · rw [hCDF r hh]
    · have whole : f ⁻¹' {q : Level | (q : ℝ) ≤ r} = univ := by
        apply eq_univ_of_forall
        intro q
        change min (q : ℝ) (z : ℝ) ≤ r
        exact (min_le_right _ _).trans (le_of_not_gt hh)
      unfold Paper.parisiCDF
      rw [hν, Measure.map_apply hf.measurable (hmeas _), whole, measure_univ, ENNReal.toReal_one]
      exact Paper.parisiCDF_le_one _ _
  let delta := ∫ q : Level, (q : ℝ) - (f q : ℝ) ∂(μ : Measure Level)
  have hdelta : 0 < delta := by
    have hann (q : Level) : 0 ≤ (q : ℝ) - (f q : ℝ) := sub_nonneg.mpr (min_le_left _ _)
    have hi := Paper.integrable_overlap_continuous (continuous_subtype_val.sub
      (continuous_subtype_val.comp hf)) μ
    apply (integral_pos_iff_support_of_nonneg hann hi).mpr
    have htop : (μ : Measure Level) {1} ≠ 0 := by
      intro h
      have hr := Marked.freeMeasure_top_atom_real D
      change (freeMeasure D).real {1} = (μ : Measure Level).real {1} at hr
      rw [measureReal_def, measureReal_def, h, ENNReal.toReal_zero] at hr
      let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite μ D.s
      exact (ENNReal.toReal_pos hzero (measure_ne_top (freeMeasure D) _)).ne' hr
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr htop) (measure_mono
      (singleton_subset_iff.mpr ?_))
    change (1 : ℝ) - min (1 : ℝ) (1 - e) ≠ 0
    rw [min_eq_right (by linarith)]
    linarith
  have meanDiff : (∫ q : Level, (q : ℝ) ∂(μ : Measure Level)) -
      (∫ q : Level, (q : ℝ) ∂(ν : Measure Level)) = delta := by
    have hq : Integrable (fun q : Level => (f q : ℝ)) (μ : Measure Level) :=
      Paper.integrable_overlap_continuous (continuous_subtype_val.comp hf) μ
    rw [hν, integral_map hf.measurable.aemeasurable measurable_subtype_coe.aestronglyMeasurable,
      ← integral_sub (Paper.integrable_overlap_continuous continuous_subtype_val μ) hq]
  let F (l : ℝ) := fieldFunctional D.N D.β D.ρ D.s (Paper.parisiMix μ ν l)
  have penalty (l : ℝ) (hl : l ∈ Icc 0 1) : F 0 ≤ F l + (speed / 2 * e * delta) * l := by
    let νl := Paper.parisiMix μ ν l
    let μl : Profile D.s := ⟨νl, parisiMix_mem_scalarFloor D.profile.property hflo hl⟩
    let Q := fun w => parisiFreeQuantile μ D.s w
    let R := fun w => parisiFreeQuantile νl D.s w
    have qle (w : ℝ) : R w ≤ Q w := by
      apply quantile_le_of_cdf_le
      intro r
      show Paper.parisiCDF μ r ≤ Paper.parisiCDF (Paper.parisiMix μ ν l) r
      rw [Paper.parisiCDF_mix _ _ _ _ hl]
      nlinarith [mul_nonneg hl.1 (sub_nonneg.mpr (hdom r))]
    have agree (w : ℝ) (h : R w < z) : Q w = R w := by
      apply le_antisymm _ (qle w)
      apply (parisiQuantile_le_iff μ (D.s + w) (R w : ℝ) (R w).property).2
      have hc := quantileLevel_le_parisiCDF_quantile νl (D.s + w)
      change quantileLevel (D.s + w) ≤ Paper.parisiCDF (Paper.parisiMix μ ν l) (R w) at hc
      rw [Paper.parisiCDF_mix _ _ _ _ hl, hCDF _ h] at hc
      convert hc using 1
      ring
    let m := freeRanks D.s
    let : IsFiniteMeasure m := Marked.freeRanks_finite D
    have RI : Integrable (fun w => (R w : ℝ)) m :=
      ((integrable_const (1 : ℝ)).mono'
        (measurable_subtype_coe.comp (parisiFreeQuantile_measurable νl _)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            change ‖(R w : ℝ)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (R w).2.1]
            exact (R w).2.2)
    have QI : Integrable (fun w => (Q w : ℝ)) m :=
      ((integrable_const (1 : ℝ)).mono'
        (measurable_subtype_coe.comp (parisiFreeQuantile_measurable μ _)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            change ‖(Q w : ℝ)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (Q w).2.1]
            exact (Q w).2.2)
    have integrableSq (η : Paper.ParisiMeasure) :
        Integrable (fun w => ((parisiFreeQuantile η D.s w : ℝ) - C w)^2) m := by
      apply (integrable_const (1 : ℝ)).mono'
        ((((measurable_subtype_coe.comp (parisiFreeQuantile_measurable η _)).sub
          hpen.2.1.1).pow_const 2).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo 0 (1-D.s))] with w hw
      have hc := hpen.2.1.2.2 w hw
      have hq := (parisiFreeQuantile η D.s w).property
      have hb := abs_le.mpr (show -(1 : ℝ) ≤ (parisiFreeQuantile η D.s w : ℝ) - C w ∧
          (parisiFreeQuantile η D.s w : ℝ) - C w ≤ 1 from
        ⟨by linarith [hc.2, hq.1], by linarith [hc.1, hq.2]⟩)
      rw [Real.norm_eq_abs, abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hcost : (∫ w, ((R w : ℝ) - C w)^2 ∂m) ≤
        (∫ w, ((Q w : ℝ) - C w)^2 ∂m) + 2 * e * (l * delta) := by
      have hmean : (∫ w, (Q w : ℝ) - (R w : ℝ) ∂m) = l * delta := by
        rw [integral_sub QI RI, rank_mean D D.profile, rank_mean D μl]
        change _ - (∫ q : Level, (q : ℝ) ∂(Paper.parisiMix μ ν l : Measure Level)) = _
        rw [Paper.integral_parisiMix continuous_subtype_val _ _ _ hl, ← meanDiff]
        ring
      calc
        _ ≤ ∫ w, ((Q w : ℝ) - C w)^2 + (2*e) * ((Q w : ℝ) - (R w : ℝ)) ∂m := by
          apply integral_mono_ae (integrableSq νl)
            ((integrableSq μ).add ((QI.sub RI).const_mul (2*e)))
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo 0 (1-D.s))] with w hw
          change ((R w : ℝ) - C w)^2 ≤
            ((Q w : ℝ) - C w)^2 + (2*e) * ((Q w : ℝ) - (R w : ℝ))
          by_cases hr : R w < z
          · rw [agree w hr, sub_self, mul_zero, add_zero]
          have hz : 1 - e ≤ (R w : ℝ) := le_of_not_gt hr
          have hqr : 0 ≤ (Q w : ℝ) - (R w : ℝ) := sub_nonneg.mpr (qle w)
          have hc := (hpen.2.1.2.2 w hw).2
          nlinarith [mul_nonneg hqr
            (show 0 ≤ 2*e - (2*C w - (Q w : ℝ) - (R w : ℝ)) by linarith)]
        _ = _ := by
          have hQI : Integrable (fun w => ((Q w : ℝ) - C w)^2) m := integrableSq μ
          have hQR : Integrable (fun w => (2*e) * ((Q w : ℝ) - (R w : ℝ))) m :=
            (QI.sub RI).const_mul (2*e)
          rw [integral_add hQI hQR, integral_const_mul, hmean]
    have hmin := hpen.2.2 μl
    change fieldFunctional D.N D.β D.ρ D.s μ + speed / 4 * (∫ w, ((Q w : ℝ) - C w)^2 ∂m)
      ≤ F l + speed / 4 * (∫ w, ((R w : ℝ) - C w)^2 ∂m) at hmin
    have h₀ : F 0 = fieldFunctional D.N D.β D.ρ D.s μ := by simp [F]
    rw [h₀]
    nlinarith [mul_le_mul_of_nonneg_left hcost (show 0 ≤ speed / 4 by positivity)]

  let deficit := vectorOverlapDeficit (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D)
  have hdecrease (q : Level) :
      deficit (f q) - deficit q ≤ -(2*e) * ((q : ℝ) - (f q : ℝ)) := by
    by_cases hh : q ≤ z
    · simp [f, min_eq_left hh]
    have hq : ¬ q ≤ z := hh
    have hlt : (1-e) < (q : ℝ) := lt_of_not_ge hq
    have ht := vectorOverlapDeficit_taylor (n := D.N) μ D.β (oldTime D) D.s
      D.positiveBeta.ne' htime (q : ℝ) (f q : ℝ) q.2 (f q).2
    change deficit (f q) ≤ deficit q +
      ((q : ℝ) - vectorMeanOverlapReal (n := D.N) μ D.β (oldTime D) D.s _ (q : ℝ)) *
        ((f q : ℝ) - (q : ℝ)) + ((f q : ℝ) - (q : ℝ))^2/2 at ht
    rw [vectorMeanOverlapReal, projIcc_of_mem _ q.2] at ht
    change deficit (f q) ≤ deficit q + ((q : ℝ) - g q) *
      ((f q : ℝ) - (q : ℝ)) + ((f q : ℝ) - (q : ℝ))^2/2 at ht
    have h1 := hgm (show q ≤ (1 : Level) from q.2.2)
    have hgap : 3*e ≤ (q : ℝ) - g q := by dsimp only [e]; dsimp only [e] at hlt; linarith
    have hfq : (f q : ℝ) = 1-e := congrArg Subtype.val (min_eq_right (le_of_lt (lt_of_not_ge hh)))
    have hx : 0 ≤ (q : ℝ) - (f q : ℝ) := by linarith
    have hxe : (q : ℝ) - (f q : ℝ) ≤ e := by linarith [q.2.2]
    nlinarith only [ht, mul_nonneg hx (sub_nonneg.mpr hgap), mul_nonneg hx (sub_nonneg.mpr hxe),
      mul_nonneg he.le hx]
  let Δ := (∫ q : Level, deficit q ∂(ν : Measure Level)) -
    (∫ q : Level, deficit q ∂(μ : Measure Level))
  have hΔ : Δ ≤ -(2*e) * delta := by
    have hc := continuous_vectorOverlapDeficit (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D)
    change Continuous deficit at hc
    have hcont : Continuous (fun q : Level => deficit q) := hc.comp continuous_subtype_val
    have hcontf : Continuous (fun q : Level => deficit (f q)) := hcont.comp hf
    have hfg : Continuous (fun q : Level => (q : ℝ) - (f q : ℝ)) :=
      continuous_subtype_val.sub (continuous_subtype_val.comp hf)
    dsimp only [Δ]
    rw [hν, integral_map hf.measurable.aemeasurable hcont.measurable.aestronglyMeasurable,
      ← integral_sub (Paper.integrable_overlap_continuous hcontf μ)
        (Paper.integrable_overlap_continuous hcont μ), ← integral_const_mul]
    exact integral_mono (Paper.integrable_overlap_continuous (hcontf.sub hcont) μ)
      ((Paper.integrable_overlap_continuous hfg μ).const_mul _) hdecrease
  have hd : HasDerivWithinAt F (speed / 2 * Δ) (Icc (0 : ℝ) 1) 0 := by
    have h := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit D.positiveSize μ ν D.β
      (oldTime D) D.s D.positiveBeta.ne' htime
    change HasDerivWithinAt F (((1-oldTime D)*D.β^2)/2 * Δ) _ _ at h
    have heq : (1-oldTime D)*D.β^2 = speed := by
      dsimp [oldTime, fieldSpeed, speed]
      ring
    rwa [heq] at h
  let slope := speed / 2 * e * delta
  have hm : IsMinOn (fun x : ℝ => F x + slope * x) (Icc 0 1) 0 := by
    intro l hl
    simpa [slope] using penalty l hl
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    simpa only [sub_zero] using
      (sub_mem_posTangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1)
        (segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) ▸ Subset.rfl))
  have hh := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hd.add ((hasDerivWithinAt_id 0 _).const_mul slope)) htangent
  rw [ContinuousLinearMap.toSpanSingleton_apply_one, mul_one] at hh
  have hle := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ speed/2 by positivity)
  dsimp [slope] at hh
  nlinarith [mul_pos (mul_pos hs he) hdelta]

private theorem no_terminal {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : freeMeasure D {1} = 0 := by
  have ht : oldTime D ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr D.timeRange.2, sub_lt_self _ (positive_time h)⟩
  have hh := h.2.2.2.2
  cases tag with
  | ordinary =>
    have c := (foundation_martingale_contact D.positiveSize D.β D.positiveBeta
      D.s D.floorRange (oldTime D) ht D.profile.val D.profile.property).contact
      (fun ν hn => hh.1 ⟨ν, hn⟩)
    have ht : (1 : Level) ∉ freeSupport D := fun hs => (lt_irrefl (1 : ℝ)) (c.2 1 hs).1
    exact measure_mono_null (singleton_subset_iff.mpr ht) Measure.measure_compl_support
  | hard =>
    obtain ⟨ν, _, _, hc⟩ := hh.2.2
    exact no_terminal_penalized D _ hc
  | middle =>
    obtain ⟨_, ν, _, hc⟩ := hh.2.2
    exact no_terminal_penalized D _ hc

end TerminalMass

namespace RankBudget

open QuantitativeFollowup

open private physical_replica_pair_law from SKUpper.Assemblies.III.TaylorOverlapTransport

private theorem charge_measurable (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fourthCharge D) := by
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let f : Level × (QuantitativePaper.Configuration D.N × QuantitativePaper.Configuration D.N) →
    ℝ := fun z =>
    |QuantitativePaper.overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D z.1| ^ 4
  have hmean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hF : Continuous f :=
    (((continuous_of_discreteTopology (f := Function.uncurry (QuantitativePaper.overlap D.N))).comp
      continuous_snd).sub (hmean.comp continuous_fst)).abs.pow 4
  have hEq (q : Level) : momentPower D q .overlap 4 =
      ∫ u, f (q, u) ∂(anisotropicBinarySpinProbability S D.profile.val D.s q : Measure _) := by
    rw [← physical_replica_pair_law D ht]
    have hu : Measurable (fun u : QuantitativePaper.Configuration D.N ×
        QuantitativePaper.Configuration D.N => f (q, u)) := measurable_of_finite _
    exact (integral_map (μ := replicaLaw D q) measurable_snd.aemeasurable hu.aestronglyMeasurable).symm
  have hcont : Continuous (fun q => momentPower D q .overlap 4) := by
    simp only [hEq]
    exact continuous_integral_probability_family f hF _
      (continuous_anisotropicBinarySpinProbability_split S D.profile.val D.s)
  exact hcont.measurable.add_const _

private def freeBudget (D : Trial) : ℝ := ∫ z, fourthCharge D z ∂freeMeasure D

private theorem freeBudget_nonneg (D : Trial) : 0 ≤ freeBudget D :=
  integral_nonneg (fun z => (fourthCharge_pos D z).le)

private abbrev rankCost (D : Trial) (w : ℝ) : ℝ := fourthCharge D (freeQuantile D w)

private theorem rankCost_integral (D : Trial) (hρ : 0 < D.ρ) :
    (∫ w, rankCost D w ∂freeRanks D.s) = freeBudget D := by
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  change (∫ w, fourthCharge D (freeQuantile D w) ∂freeRanks D.s) = _
  rw [← integral_map hm.aemeasurable (charge_measurable D hρ).aestronglyMeasurable, hmap]
  rfl

private theorem rankCost_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (rankCost D) (freeRanks D.s) := by
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have h := fourthCharge_integrable D hρ
  rw [← hmap] at h
  exact h.comp_measurable (parisiFreeQuantile_measurable D.profile.val D.s)

private theorem rank_support (D : Trial) (hzero : freeMeasure D {1} = 0) :
    ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ∈ freeSupport D ∧ freeQuantile D w ≠ 1 := by
  have h : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D ∧ z ≠ 1 := by
    have h1 : ∀ᵐ z ∂freeMeasure D, z ≠ 1 := ae_iff.mpr (by simpa using hzero)
    have hs : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D := (freeMeasure D).support_mem_ae
    exact hs.and h1
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  rw [← hmap] at h
  exact ae_of_ae_map (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable h

private theorem addresses_supported {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (hp : Priced D budget H) (hk : 0 < k) (hzero : freeMeasure D {1} = 0) :
    ∀ᵐ a ∂addressRankMeasure D H.skeleton, legalChoice D H.skeleton a ∧
      (choiceAddress D H.skeleton a).2 ∈ freeSupport D ∧ (choiceAddress D H.skeleton a).2 ≠ 1 := by
  let T := H.skeleton
  refine ((addressRankMeasureLaw D _ k T hk).2.1).and ?_
  let s : Set Level := freeSupport D ∩ {1}ᶜ
  have hs : MeasurableSet s := (freeMeasure D).isClosed_support.measurableSet.inter
    (measurableSet_singleton _).compl
  have hms : MeasurableSet {a | (choiceAddress D T a).2 ∈ s} :=
    ((measurable_snd).comp (measurable_choiceAddress D T)) hs
  change ∀ᵐ a ∂addressRankMeasure D T, (choiceAddress D T a).2 ∈ s
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i hi
  rw [ae_add_measure_iff]
  constructor
  · by_cases hd : 1 < outgoingCount T i
    · apply Measure.ae_smul_measure
      have ha := priced_structural hp hd
      exact (ae_dirac_iff hms).2 ⟨ha.1, ha.2.1⟩
    · have hout : (outgoingCount T i : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hd
      have hz : (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hout) (Paper.parisiCDF_nonneg _ _)
      rw [ENNReal.ofReal_eq_zero.mpr hz, zero_smul]
      simp
  · have hm : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice H.vertices)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    exact (ae_map_iff hm.aemeasurable hms).2 (ae_restrict_of_ae (rank_support D hzero))

private abbrev addrCost (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (a : AddressChoice v) : ℝ :=
  fourthCharge D (choiceAddress D T a).2

private theorem address_cost_bound {D : Trial} {budget : ℝ} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (hp : Priced D budget H) (hb : 0 ≤ budget)
    (hk : k ≤ 16) (hv : H.vertices+1 ≤ 40) :
    Integrable (addrCost D H.skeleton) (addressRankMeasure D H.skeleton) ∧
      (∫ a, addrCost D H.skeleton a ∂addressRankMeasure D H.skeleton) ≤
        2300 * (budget + freeBudget D) := by
  let T := H.skeleton
  let w (i : Fin (H.vertices+1)) := ((outgoingCount T i : ℝ)-1) * cdf D (T.level i)
  let atom i := ENNReal.ofReal (w i) • Measure.dirac (Sum.inl i : AddressChoice H.vertices)
  let f (i : Fin (H.vertices+1)) (r : ℝ) : AddressChoice H.vertices := .inr (i,r)
  let chart i := (freeRanks D.s).restrict {r | legalAddress T (i, freeQuantile D r)}
  let g := addrCost D T
  have hg : Measurable g :=
    (charge_measurable D hρ).comp (measurable_snd.comp (measurable_choiceAddress D T))
  have hf (i : Fin (H.vertices+1)) : Measurable (f i) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hA (i : Fin (H.vertices+1)) : Integrable g (atom i) :=
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hR (i : Fin (H.vertices+1)) : Integrable g ((chart i).map (f i)) :=
    (integrable_map_measure hg.aestronglyMeasurable (hf i).aemeasurable).2
      (rankCost_integrable D hρ).restrict
  change Integrable g (∑ i, (atom i + (chart i).map (f i))) ∧
    (∫ a, g a ∂(∑ i, (atom i + (chart i).map (f i)))) ≤ _
  refine ⟨integrable_finsetSum_measure.2 (fun i _ => (hA i).add_measure (hR i)), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => (hA i).add_measure (hR i))]
  have atAtom (i : Fin (H.vertices+1)) : (∫ a, g a ∂atom i) ≤ 56 * budget := by
    dsimp only [atom]
    rw [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul]
    change (ENNReal.ofReal (w i)).toReal * fourthCharge D (T.level i) ≤ _
    by_cases hd : 1 < outgoingCount T i
    · have hcount : outgoingCount T i ≤ H.vertices+1+k := by
        unfold outgoingCount
        simpa using add_le_add
          (Finset.card_filter_le Finset.univ (fun j => j ≠ 0 ∧ T.parent j = i))
          (Finset.card_filter_le Finset.univ (fun a => T.terminal a = i))
      have hw₀ : 0 ≤ w i := mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast hd.le)) (Paper.parisiCDF_nonneg _ _)
      have hw₁ : w i ≤ 56 := by
        have hout : (outgoingCount T i : ℝ) ≤ 56 := by
          exact_mod_cast (by omega : outgoingCount T i ≤ 56)
        calc
          w i ≤ ((outgoingCount T i : ℝ)-1) * 1 :=
            mul_le_mul_of_nonneg_left (Paper.parisiCDF_le_one _ _)
              (sub_nonneg.mpr (by exact_mod_cast hd.le))
          _ ≤ _ := by linarith
      rw [ENNReal.toReal_ofReal hw₀]
      exact mul_le_mul hw₁ (priced_structural hp hd).2.2 (fourthCharge_pos D _).le (by norm_num)
    · have hout : (outgoingCount T i : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hd
      have hw₀ : w i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hout) (Paper.parisiCDF_nonneg _ _)
      rw [ENNReal.ofReal_eq_zero.mpr hw₀, ENNReal.toReal_zero, zero_mul]
      positivity
  have atRank (i : Fin (H.vertices+1)) : (∫ a, g a ∂(chart i).map (f i)) ≤ freeBudget D := by
    rw [integral_map (hf i).aemeasurable hg.aestronglyMeasurable, ← rankCost_integral D hρ]
    exact setIntegral_le_integral (rankCost_integrable D hρ)
      (Eventually.of_forall (fun r => (fourthCharge_pos D _).le))
  calc
    _ ≤ ∑ _ : Fin (H.vertices+1), (56 * budget + freeBudget D) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_add_measure (hA i) (hR i)]
      exact add_le_add (atAtom i) (atRank i)
    _ ≤ 40 * (56 * budget + freeBudget D) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity [freeBudget_nonneg D])
    _ ≤ _ := by linarith [freeBudget_nonneg D]

end RankBudget

open RankBudget

private theorem abs_integral_affine {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f g : α → ℝ) (L b : ℝ) (hg : Integrable g μ)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ L * (b + g x)) :
    |∫ x, f x ∂μ| ≤ L * (b * μ.real univ + ∫ x, g x ∂μ) := by
  have hI : Integrable (fun x => L * (b + g x)) μ := ((integrable_const b).add hg).const_mul L
  calc
    _ ≤ ∫ x, L * (b + g x) ∂μ :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le (f := f) hI (by simpa only [Real.norm_eq_abs] using hf))
    _ = _ := by rw [integral_const_mul, integral_add (integrable_const b) hg,
      integral_const, smul_eq_mul, mul_comm (μ.real univ) b]

private theorem abs_sum_const_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (b : ℝ)
    (h : ∀ i, |f i| ≤ b) : |∑ i, f i| ≤ (Fintype.card ι : ℝ) * b := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 600000 in
private theorem ranked_budget {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (hk : 0 < k)
    (hk16 : k ≤ 16) (F : RankedSourceTests v k) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hρ : 0 < D.ρ)
    (hAddr : Integrable (addrCost D T) (addressRankMeasure D T))
    (hInt : (∫ a, addrCost D T a ∂addressRankMeasure D T) ≤ 2300 * B)
    (hFree : freeBudget D ≤ B)
    (hOld : ∀ i j, |F.oldPair i j| ≤ L * B)
    (hOldFresh : ∀ i, ∀ᵐ a ∂addressRankMeasure D T,
      |F.oldFresh i a| ≤ L * (B + addrCost D T a))
    (hSeparate : ∀ᵐ a ∂addressRankMeasure D T, ∀ᵐ b ∂addressRankMeasure D T,
      |F.separate a b| ≤ L * (B + addrCost D T a + addrCost D T b))
    (hSame : ∀ᵐ a ∂addressRankMeasure D T, |F.same a| ≤ L * (B + addrCost D T a))
    (hBranch : ∀ᵐ a ∂addressRankMeasure D T,
      ∀ᵐ w ∂((freeRanks D.s).restrict {w | (choiceAddress D T a).2 < freeQuantile D w}),
        |F.branch a w| ≤ L * (B + addrCost D T a + rankCost D w))
    (hIndependent : ∀ᵐ w ∂freeRanks D.s, |F.independent w| ≤ L * (B + rankCost D w)) :
    |rankedSourceEvaluation D T F| ≤ 1000000 * L * B := by
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let g := addrCost D T
  let z := rankCost D
  let : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  let : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hI : Integrable z ν := rankCost_integrable D hρ
  have hUi : (∫ w, z w ∂ν) ≤ B := (rankCost_integral D hρ).trans_le hFree
  have hν : ν.real univ ≤ 1 := Marked.freeRanks_real_univ_le D
  have hk' : (k : ℝ) ≤ 16 := by exact_mod_cast hk16
  have hω : ω.real univ ≤ 16 := (Marked.addressRankMeasure_real_univ_le D T hk).trans hk'
  have mulMass (x : ℝ) (hx : 0 ≤ x) : x * ω.real univ ≤ 16 * x := by
    rw [mul_comm 16]
    exact mul_le_mul_of_nonneg_left hω hx
  have h₀ : |∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j| ≤ 256 * (L * B) := by
    have hpair (i j : Fin k) : |(if i = j then 0 else F.oldPair i j)| ≤ L * B := by
      split <;> simp_all only [abs_zero, mul_nonneg]
    have hx (i : Fin k) :
        |∑ j : Fin k, if i = j then 0 else F.oldPair i j| ≤ 16 * (L * B) :=
      (abs_sum_const_le _ _ (hpair i)).trans (by
        simp only [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right hk' (mul_nonneg hL hB))
    apply (abs_sum_const_le _ _ hx).trans
    simp only [Fintype.card_fin]
    nlinarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ 16 * (L * B) by positivity)]
  have h₁ : |2 * ∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω| ≤ 74112 * (L * B) := by
    have hi (i : Fin k) : |∫ a, F.oldFresh i a ∂ω| ≤ L * (2316 * B) :=
      (abs_integral_affine _ _ L B hAddr (hOldFresh i)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [mulMass B hB, hInt]) hL)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hs := abs_sum_const_le _ _ hi
    simp only [Fintype.card_fin] at hs
    have hh := mul_le_mul_of_nonneg_right hk' (show 0 ≤ L * (2316 * B) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (hs.trans hh) (by norm_num : (0 : ℝ) ≤ 2)]
  have h₂ : |∫ a, ∫ b, F.separate a b ∂ω ∂ω| ≤ 625856 * (L * B) := by
    have hin : ∀ᵐ a ∂ω, |∫ b, F.separate a b ∂ω| ≤ (16*L) * (2301*B + g a) := by
      filter_upwards [hSeparate] with a ha
      apply (abs_integral_affine _ _ L (B + g a) hAddr ha).trans
      rw [show (16*L) * (2301*B + g a) = L * (16 * (2301*B + g a)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hL
      have hg : 0 ≤ g a := (fourthCharge_pos D _).le
      linarith only [mulMass (B + g a) (add_nonneg hB hg), hInt, hB]
    apply (abs_integral_affine _ _ (16*L) (2301*B) hAddr hin).trans
    have hx : (2301*B) * ω.real univ + ∫ a, g a ∂ω ≤ 39116 * B := by
      linarith only [mulMass (2301*B) (by positivity), hInt]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
  have h₃ : |∫ a, cdf D (choiceAddress D T a).2 * F.same a ∂ω| ≤ 2316 * (L * B) := by
    have hn : ∀ᵐ a ∂ω, |cdf D (choiceAddress D T a).2 * F.same a| ≤ L * (B + g a) := by
      filter_upwards [hSame] with a ha
      rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D (choiceAddress D T a).2 from
        Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans ha
    apply (abs_integral_affine _ _ L B hAddr hn).trans
    rw [show 2316 * (L * B) = L * (2316 * B) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [mulMass B hB, hInt]) hL
  have h₄ : |∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂ν) ∂ω|
      ≤ 2332 * (L * B) := by
    have hin : ∀ᵐ a ∂ω,
        |∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂ν| ≤
          L * (2*B + g a) := by
      filter_upwards [hBranch] with a ha
      let s := {w | (choiceAddress D T a).2 < freeQuantile D w}
      have hm : (ν.restrict s).real univ ≤ 1 :=
        (by rw [measureReal_restrict_apply_univ]; exact (measureReal_mono (subset_univ _)).trans hν)
      have hs : (∫ w in s, z w ∂ν) ≤ B :=
        (setIntegral_le_integral hI (Eventually.of_forall (fun r => (fourthCharge_pos D _).le))).trans hUi
      have hg : 0 ≤ g a := (fourthCharge_pos D _).le
      apply (abs_integral_affine _ _ L (B+g a) hI.restrict ha).trans
      have hh := mul_le_mul_of_nonneg_left hm (add_nonneg hB hg)
      exact mul_le_mul_of_nonneg_left (by linarith only [hh, hs]) hL
    apply (abs_integral_affine _ _ L (2*B) hAddr hin).trans
    rw [show 2332 * (L * B) = L * (2332 * B) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [mulMass (2*B) (by positivity), hInt]) hL
  have h₅ : |D.s * ∫ w, F.independent w ∂ν| ≤ 2 * (L * B) := by
    have h := abs_integral_affine _ _ L B hI hIndependent
    rw [abs_mul, abs_of_pos D.floorRange.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (D.floorRange.2.trans (by norm_num))).trans
    apply h.trans
    rw [show 2 * (L * B) = L * (2*B) by ring]
    have hn := mul_le_mul_of_nonneg_left hν hB
    exact mul_le_mul_of_nonneg_left (by linarith only [hn, hUi]) hL
  have triangle (o a b c d e : ℝ) :
      |o-a+b+c+d+e| ≤ |o|+|a|+|b|+|c|+|d|+|e| := by
    linarith only [abs_sub o a, abs_add_le (o-a) b, abs_add_le (o-a+b) c,
      abs_add_le (o-a+b+c) d, abs_add_le (o-a+b+c+d) e]
  unfold rankedSourceEvaluation
  apply (triangle _ _ _ _ _ _).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃) h₄) h₅).trans
  nlinarith only [mul_nonneg hL hB]

namespace Jet

private structure Factor (D : Trial) where
  arity : ℕ
  history : HistoryTree arity
  plain : SourceTest D arity
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ σ, |plain σ| ≤ cap
  pairs : List (Fin arity × Fin arity)
  distinct : ∀ p ∈ pairs, p.1 ≠ p.2

private abbrev defect {D : Trial} (X : Factor D) (p : Fin X.arity × Fin X.arity)
    (σ : Fin X.arity → SourceSpin D) : ℝ :=
  sourceDefect D (pairMeet X.history.original p) (σ p.1) (σ p.2)

private abbrev Factor.raw {D : Trial} (X : Factor D) : RawTreeTest D :=
  ⟨X.arity, X.history, fun σ => X.plain σ * (X.pairs.map (fun p => defect X p σ)).prod⟩

private theorem probe_abs (D : Trial) (c : Fin 2) (σ : SourceSpin D) :
    |sourceProbeFeature D c σ| = 1 := by
  unfold sourceProbeFeature
  cases σ (probeSite D c) <;> norm_num [Paper.spinSign]

private def Factor.insert {D : Trial} (X : Factor D) (A : AddressedAppend X.history)
    (color : Fin 2) : Factor D where
  arity := A.arity
  history := A.after
  plain := fun σ => X.plain (σ ∘ A.keep.spin) *
    (sourceProbeFeature D color (σ A.first) * sourceProbeFeature D color (σ A.second))
  cap := X.cap
  nonneg := X.nonneg
  bound := fun σ => by
    rw [abs_mul, abs_mul, probe_abs, probe_abs, one_mul, mul_one]
    exact X.bound _
  pairs := X.pairs.map (fun p => (A.keep.spin p.1, A.keep.spin p.2)) ++ [(A.first,A.second)]
  distinct := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact fun he => X.distinct q hq (A.keep.spin_injective he)
    · rw [List.mem_singleton.mp h]
      exact A.distinct

private theorem Factor.insert_raw {D : Trial} (X : Factor D) (A : AddressedAppend X.history)
    (color : Fin 2) :
    (X.insert A color).raw = X.raw.insert A (sourcePairTest D color (sourceDefect D)) := by
  have hp (σ : Fin A.arity → SourceSpin D) :
      X.plain (σ ∘ A.keep.spin) *
        (sourceProbeFeature D color (σ A.first) * sourceProbeFeature D color (σ A.second)) *
        ((X.insert A color).pairs.map (fun p => defect (X.insert A color) p σ)).prod =
      X.plain (σ ∘ A.keep.spin) * (X.pairs.map (fun p => defect X p (σ ∘ A.keep.spin))).prod *
        sourcePairTest D color (sourceDefect D) (pairMeet A.after.original (A.first, A.second))
          (σ A.first) (σ A.second) := by
    simp only [Factor.insert, List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, Function.comp_def, mul_one, defect,
      appendMeet sameOriginalTerminal_of_contraction, sourcePairTest]
    ring
  unfold Factor.raw RawTreeTest.insert insertedTest
  exact congrArg (fun f => RawTreeTest.mk A.arity A.after f) (funext hp)

private def independentFactor (D : Trial) (H : HistoryTree 2) (color : Fin 2) : Factor D where
  arity := 2
  history := H
  plain := fun σ => sourceProbeFeature D color (σ 0) * sourceProbeFeature D color (σ 1)
  cap := 1
  nonneg := zero_le_one
  bound := fun σ => by rw [abs_mul, probe_abs, probe_abs, one_mul]
  pairs := [(0,1)]
  distinct := by intro p hp; rw [List.mem_singleton.mp hp]; decide

private theorem independent_raw (D : Trial) (H : HistoryTree 2) (color : Fin 2) :
    (independentFactor D H color).raw =
      rawIndependentTest D H (sourcePairTest D color (sourceDefect D)) := by
  unfold Factor.raw rawIndependentTest
  congr 1
  funext σ
  simp only [independentFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, sourcePairTest, defect, pairMeet]
  rfl

private def arities {D : Trial} (xs : List (Factor D)) : ℕ := (xs.map Factor.arity).sum
private def degrees {D : Trial} (xs : List (Factor D)) : ℕ := (xs.map (fun X => X.pairs.length)).sum
private def caps {D : Trial} (xs : List (Factor D)) : ℝ := (xs.map Factor.cap).prod

private theorem caps_nonneg {D : Trial} (xs : List (Factor D)) : 0 ≤ caps xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons X xs ih => exact mul_nonneg X.nonneg ih

private theorem pad_four (xs : List ℝ) (hx : xs.length ≤ 4) :
    (∏ a : Fin 4, xs[a.val]?.getD 1) = xs.prod := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩⟩⟩ <;>
    simp [Fin.prod_univ_four, mul_assoc] at hx ⊢
  omega

private theorem scaled_prod (xs : List ℝ) (r : ℝ) :
    (xs.map (fun x => x / r)).prod = xs.prod / r ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ', mul_div_mul_comm]

private def envelopeRadius (C b : ℝ) := Real.sqrt (Real.sqrt (C*b))

private theorem envelopeRadius_pos {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    0 < envelopeRadius C b := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (mul_pos hC hb))

private theorem envelopeRadius_pow {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    envelopeRadius C b ^ 4 = C*b := by
  have hcb : 0 ≤ C*b := mul_nonneg hC.le hb.le
  unfold envelopeRadius
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hcb]

set_option maxHeartbeats 500000 in
private theorem Factor.value_bound {D : Trial} (X : Factor D) (ζ : SourceParameters)
    (C b : ℝ) (hC : 0 < C) (hb : 0 < b) (hdeg : X.pairs.length ≤ 4)
    (norm : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) X.history.original.level X.history.original.tree))
    (hprice : ∀ p ∈ X.pairs,
      originalTestValue D ζ X.history.original (fun σ => |defect X p σ| ^ 4) ≤ C * b) :
    |X.raw.value ζ| ≤ X.cap * envelopeRadius C b ^ X.pairs.length := by
  let G := X.history.original
  let μ := rawLaw (twoProbeRow D ζ) G.level G.tree
  let : IsProbabilityMeasure μ := norm
  let r := envelopeRadius C b
  have hr : 0 < r := envelopeRadius_pos hC hb
  have hr4 : r ^ 4 = C*b := envelopeRadius_pow hC hb
  let σ (y : TaylorSourceRecord D G) (i : Fin X.arity) := spinAt (G.labels i) y.2
  let F (y : TaylorSourceRecord D G) := X.plain (σ y)
  let Δ (i : Fin 4) (s : Fin X.arity → SourceSpin D) :=
    ((X.pairs.map (fun p => defect X p s / r))[i.val]?).getD 1
  let δ (i : Fin 4) (y : TaylorSourceRecord D G) := Δ i (σ y)
  have hI (i : Fin 4) : Integrable (fun y => |δ i y|^4) μ :=
    record_test_integrable G μ (fun s => |Δ i s|^4)
  have hmoment (i : Fin 4) : (∫ y, |δ i y|^4 ∂μ) ≤ 1 := by
    by_cases hi : i.val < X.pairs.length
    · have hpair : X.pairs[i.val] ∈ X.pairs := List.getElem_mem _
      have h := hprice _ hpair
      have hd (y : TaylorSourceRecord D G) : δ i y = defect X X.pairs[i.val] (σ y) / r := by
        simp [δ, Δ, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp only [hd, abs_div, abs_of_pos hr, div_pow]
      rw [integral_div]
      exact (div_le_iff₀ (pow_pos hr 4)).2 (by rw [one_mul, hr4]; exact h)
    · have hd (y : TaylorSourceRecord D G) : δ i y = 1 := by
        simp [δ, Δ, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      simp [hd]
  have hpay : |∫ y, F y * ∏ i, δ i y ∂μ| ≤ X.cap := by
    refine (quartic_integral_le μ F δ X.cap X.nonneg
      (Eventually.of_forall (fun y => X.bound (σ y))) hI).trans ?_
    have hs : (∑ i : Fin 4, ∫ y, |δ i y|^4 ∂μ) ≤ 4 := by
      calc
        _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hmoment i)
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hs (by positivity [X.nonneg])).trans_eq (by ring)
  have hp (y : TaylorSourceRecord D G) :
      X.raw.test (σ y) = (F y * ∏ i, δ i y) * r ^ X.pairs.length := by
    have h := pad_four (X.pairs.map (fun p => defect X p (σ y) / r)) (by simpa using hdeg)
    change (∏ i, δ i y) = _ at h
    have hmap : (X.pairs.map (fun p => defect X p (σ y) / r)) =
        ((X.pairs.map (fun p => defect X p (σ y))).map (fun x => x / r)) := by
      simp only [List.map_map, Function.comp_def]
    rw [h, hmap, scaled_prod, List.length_map]
    change _ = F y * ((X.pairs.map (fun p => defect X p (σ y))).prod / r ^ X.pairs.length) *
      r ^ X.pairs.length
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  change |∫ y, X.raw.test (σ y) ∂μ| ≤ _
  have heq : (∫ y, X.raw.test (σ y) ∂μ) =
      ∫ y, (F y * ∏ i, δ i y) * r ^ X.pairs.length ∂μ :=
    integral_congr_ae (Eventually.of_forall hp)
  rw [heq, integral_mul_const, abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
  exact mul_le_mul_of_nonneg_right hpay (pow_nonneg hr.le _)

private structure Ready {D : Trial} (n : ℕ) (budget : ℝ) (xs : List (Factor D)) : Prop where
  arity : arities xs + 2*n ≤ 16
  degree : degrees xs + n = 4
  histories : ∀ X ∈ xs, 0 < X.arity ∧ X.history.vertices+1 + 4*n ≤ 40 ∧
    Priced D budget X.history

private theorem arities_append {D : Trial} (xs ys : List (Factor D)) :
    arities (xs ++ ys) = arities xs + arities ys := by simp [arities, List.sum_append]

private theorem degrees_append {D : Trial} (xs ys : List (Factor D)) :
    degrees (xs ++ ys) = degrees xs + degrees ys := by simp [degrees, List.sum_append]

private theorem caps_append {D : Trial} (xs ys : List (Factor D)) :
    caps (xs ++ ys) = caps xs * caps ys := by simp [caps, List.prod_append]

private theorem arity_mem {D : Trial} (xs : List (Factor D)) {X : Factor D} (hX : X ∈ xs) :
    X.arity ≤ arities xs := List.le_sum_of_mem (List.mem_map_of_mem hX)

private theorem degrees_mem {D : Trial} (xs : List (Factor D)) {X : Factor D} (hX : X ∈ xs) :
    X.pairs.length ≤ degrees xs := List.le_sum_of_mem (List.mem_map_of_mem hX)

private theorem length_le_arities {D : Trial} (xs : List (Factor D))
    (h : ∀ X ∈ xs, 0 < X.arity) : xs.length ≤ arities xs := by
  induction xs with
  | nil => exact le_rfl
  | cons X xs ih =>
    have hX := h X (by simp)
    have htail := ih (fun Z hZ => h Z (by simp [hZ]))
    change xs.length+1 ≤ X.arity + arities xs
    omega

private theorem Ready.replace {D : Trial} {n : ℕ} {b b' : ℝ}
    (pre : List (Factor D)) (X : Factor D) (post ys : List (Factor D))
    (h : Ready (n+1) b (pre ++ X :: post)) (hb : b ≤ b')
    (ha : arities ys ≤ X.arity+2) (hd : degrees ys = X.pairs.length+1)
    (hs : ∀ Y ∈ ys, 0 < Y.arity ∧ Y.history.vertices+1 + 4*n ≤ 40 ∧
      Priced D b' Y.history) :
    Ready n b' (pre ++ ys ++ post) := by
  refine ⟨?_, ?_, ?_⟩
  · have hOld := h.arity
    rw [arities_append] at hOld
    change (arities pre + (X.arity + arities post)) + 2*(n+1) ≤ 16 at hOld
    simp only [arities_append]
    omega
  · have hOld := h.degree
    rw [degrees_append] at hOld
    change (degrees pre + (X.pairs.length + degrees post)) + (n+1) = 4 at hOld
    simp only [degrees_append]
    omega
  · intro Y hY
    have old (hY : Y ∈ pre ++ X :: post) :
        0 < Y.arity ∧ Y.history.vertices+1 + 4*n ≤ 40 ∧ Priced D b' Y.history := by
      have ho := h.histories Y hY
      exact ⟨ho.1, by omega, ho.2.2.mono hb⟩
    simp only [List.mem_append] at hY
    rcases hY with (hY | hY) | hY
    · exact old (List.mem_append_left _ hY)
    · exact hs Y hY
    · exact old (List.mem_append_right _ (List.mem_cons_of_mem _ hY))

private theorem caps_replace {D : Trial} {pre post ys : List (Factor D)} {X : Factor D}
    (h : caps ys = X.cap) : caps (pre ++ ys ++ post) = caps (pre ++ X :: post) := by
  simp only [caps_append, h]
  change (caps pre * X.cap) * caps post = caps pre * (X.cap * caps post)
  exact mul_assoc _ _ _

private abbrev GoodRank (D : Trial) (w : ℝ) : Prop :=
  w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧ freeQuantile D w ≠ 1

private abbrev GoodAddress (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (a : AddressChoice v) : Prop :=
  legalChoice D T a ∧ (choiceAddress D T a).2 ∈ freeSupport D ∧ (choiceAddress D T a).2 ≠ 1

private def ValidWithin {D : Trial} {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ a | .same a => GoodAddress D H.skeleton a
  | .separate a b => GoodAddress D H.skeleton a ∧ GoodAddress D H.skeleton b
  | .branch a w => GoodAddress D H.skeleton a ∧ GoodRank D w ∧
    (choiceAddress D H.skeleton a).2 < freeQuantile D w

private def withinCost {D : Trial} {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → ℝ
  | .oldPair _ _ _ => 0
  | .oldFresh _ a | .same a => addrCost D H.skeleton a
  | .separate a b => addrCost D H.skeleton a + addrCost D H.skeleton b
  | .branch a w => addrCost D H.skeleton a + rankCost D w

private theorem withinCost_nonneg {D : Trial} {k : ℕ} (H : HistoryTree k)
    (u : WithinMove H.vertices k) : 0 ≤ withinCost (D := D) H u := by
  cases u <;> simp only [withinCost]
  all_goals first | exact le_rfl | exact (fourthCharge_pos D _).le |
    exact add_nonneg (fourthCharge_pos D _).le (fourthCharge_pos D _).le

private theorem within_adds_price {D : Trial} {k : ℕ} (H : HistoryTree k) {b : ℝ}
    (hb : 0 ≤ b) (old : Priced D b H) (A : AddressedSource D H)
    (hg : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : ValidWithin (D := D) H u) :
    Priced D (b + withinCost (D := D) H u) (u.apply A).after ∧
      (u.apply A).after.vertices+1 ≤ H.vertices+1+4 := by
  let cost := withinCost (D := D) H u
  have hcost := withinCost_nonneg (D := D) H u
  have hp := old.mono (le_add_of_nonneg_right hcost)
  have good (a : AddressChoice H.vertices) (ha : GoodAddress D H.skeleton a)
      (h : addrCost D H.skeleton a ≤ cost) :
      legalAddress H.skeleton (choiceAddress D H.skeleton a) ∧
        Paid D (b+cost) (choiceAddress D H.skeleton a).2 :=
    ⟨legal_address_of_choice ha.1, ha.2.1, ha.2.2, h.trans (le_add_of_nonneg_left hb)⟩
  refine priced_within A hg hp u ?_ ?_ ?_
  · intro a ha
    cases u with
    | oldPair i j h => simp [withinAddresses] at ha
    | oldFresh i p => exact List.mem_singleton.mp ha ▸ good p hu le_rfl
    | same p => exact List.mem_singleton.mp ha ▸ good p hu le_rfl
    | separate p q =>
      simp only [withinAddresses, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · apply good p hu.1
        exact le_add_of_nonneg_right (fourthCharge_pos D _).le
      · apply good q hu.2
        exact le_add_of_nonneg_left (fourthCharge_pos D _).le
    | branch p w =>
      rw [List.mem_singleton.mp ha]
      apply good p hu.1
      exact le_add_of_nonneg_right (fourthCharge_pos D _).le
  · cases u with
    | oldPair => trivial
    | oldFresh => exact hu.1
    | same => exact hu.1
    | separate => exact ⟨hu.1.1, hu.2.1⟩
    | branch => exact hu.1.1
  · cases u with
    | branch p w =>
      refine ⟨hu.2.1.1, hu.2.2, hu.2.1.2.1, hu.2.1.2.2, ?_⟩
      change rankCost D w ≤ b + (addrCost D H.skeleton p + rankCost D w)
      exact (le_add_of_nonneg_left (fourthCharge_pos D _).le).trans (le_add_of_nonneg_left hb)
    | _ => trivial

private theorem updated_within {D : Trial} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (pre : List (Factor D)) (X : Factor D) (post : List (Factor D))
    (h : Ready (n+1) b (pre ++ X :: post))
    (A : AddressedSource D X.history) (geom : CanonicalAppendGeometry A) (color : Fin 2)
    (u : WithinMove X.history.vertices X.arity) (hu : ValidWithin (D := D) X.history u) :
    Ready n (b+withinCost (D := D) X.history u) (pre ++ [X.insert (u.apply A) color] ++ post) := by
  have hX := h.histories X (by simp)
  obtain ⟨hp, hv⟩ := within_adds_price X.history hb hX.2.2 A geom u hu
  have hl := Marked.addressedAppend_arity_bounds (u.apply A)
  apply h.replace pre X post [X.insert (u.apply A) color] (le_add_of_nonneg_right (withinCost_nonneg X.history u))
  · exact hl.2
  · simp [degrees, Factor.insert]
  · intro Y hY
    obtain rfl := List.mem_singleton.mp hY
    have hvOld := hX.2.1
    exact ⟨hX.1.trans_le hl.1, by change (u.apply A).after.vertices+1+4*n ≤ 40; omega, hp⟩

private theorem updated_independent {D : Trial} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (pre : List (Factor D)) (X : Factor D) (post : List (Factor D))
    (h : Ready (n+1) b (pre ++ X :: post))
    (A : AddressedSource D X.history) (geom : CanonicalAppendGeometry A) (color : Fin 2)
    (w : ℝ) (hw : GoodRank D w) :
    Ready n (b + rankCost D w) (pre ++ [X, independentFactor D (A.independent w) color] ++ post) := by
  have hX := h.histories X (by simp)
  have hd := h.degree
  have hB := le_add_of_nonneg_right (a := b) (fourthCharge_pos D (freeQuantile D w)).le
  obtain ⟨hp, hv⟩ :=
    priced_independent A geom hw.1 ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left hb⟩
  apply h.replace pre X post [X, independentFactor D (A.independent w) color] hB
  · simp [arities, independentFactor]
  · simp [degrees, independentFactor]
  · intro Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · have hh := hX.2.1
      exact ⟨hX.1, by omega, hX.2.2.mono hB⟩
    · have hn : n ≤ 3 := by omega
      refine ⟨by change 0 < 2; decide, ?_, hp⟩
      change (A.independent w).vertices+1+4*n ≤ 40
      omega

private theorem product_rule_bound {D : Trial} (A : SourceChoices D) (color : Fin 2)
    (xs : List (Factor D)) (receive : List (RawTreeTest D) → ℝ) (M : ℝ)
    (h : ∀ (pre : List (Factor D)) (X : Factor D) (post : List (Factor D)),
      xs = pre ++ X :: post →
      |sourceEvaluationFor X.raw (A X.arity X.history) (sourcePairTest D color (sourceDefect D))
        (fun ys => receive (pre.map Factor.raw ++ ys ++ post.map Factor.raw))| ≤ M) :
    |differentiateSourceProduct A color receive (xs.map Factor.raw)| ≤ (xs.length : ℝ) * M := by
  induction xs generalizing receive with
  | nil => simp [differentiateSourceProduct]
  | cons X xs ih =>
    have hx := h [] X xs rfl
    have hs := ih (fun ys => receive (X.raw :: ys)) (by
      intro pre Y post heq
      exact h (X :: pre) Y post (congrArg (X :: ·) heq))
    rw [List.map_cons, differentiateSourceProduct]
    exact (abs_add_le _ _).trans ((add_le_add hx hs).trans_eq
      (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring))

private theorem incident_bound (D : Trial) : |incidentVariance D / 2| ≤ D.β^2 + 1 := by
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have ht1 : oldTime D ≤ 1 := oldTimeBound D
  have hs : 0 ≤ ((D.N : ℝ) - 1)/(D.N : ℝ) := div_nonneg (sub_nonneg.mpr hn1) hn.le
  have hs1 : ((D.N : ℝ) - 1)/(D.N : ℝ) ≤ 1 := (div_le_one hn).2 (by linarith)
  have hdef : incidentVariance D = D.β ^ 2 * oldTime D * (((D.N : ℝ)-1)/(D.N : ℝ)) := by
    unfold incidentVariance
    ring
  rw [hdef, abs_of_nonneg (by positivity)]
  have hh := (mul_le_of_le_one_right (by positivity : 0 ≤ D.β ^ 2 * oldTime D) hs1).trans
    (mul_le_of_le_one_right (sq_nonneg _) ht1)
  linarith only [hh, sq_nonneg D.β]

private def stepConstant (D : Trial) : ℝ := 16000000 * (D.β^2 + 1)

private theorem stepConstant_pos (D : Trial) : 0 < stepConstant D := by
  unfold stepConstant
  positivity

private def RestPrice (D : Trial) (ζ : SourceParameters) (C : ℝ) : Prop :=
  ∀ (l : ℕ), 0 < l → l ≤ 16 → ∀ (H : HistoryTree l) (i j : Fin l), i ≠ j →
    let q := pairMeet H.original (i,j)
    q ∈ freeSupport D → q ≠ 1 →
    originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ i) (σ j)| ^ 4) ≤
      C * fourthCharge D q

private theorem factor_product_bound {D : Trial} (xs : List (Factor D)) (ζ : SourceParameters)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ X ∈ xs, |X.raw.value ζ| ≤ X.cap * r ^ X.pairs.length) :
    |(xs.map (fun X => X.raw.value ζ)).prod| ≤ caps xs * r ^ degrees xs := by
  induction xs with
  | nil => simp [caps, degrees]
  | cons X xs ih =>
    change |X.raw.value ζ * (xs.map (fun X => X.raw.value ζ)).prod| ≤
      (X.cap * caps xs) * r ^ (X.pairs.length + degrees xs)
    rw [abs_mul, pow_add]
    exact (mul_le_mul (h X (by simp))
      (ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ))) (abs_nonneg _)
      (mul_nonneg X.nonneg (pow_nonneg hr _))).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
private theorem jet_budget {D : Trial} (hρ : 0 < D.ρ) (hzero : freeMeasure D {1} = 0)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (ζ : SourceParameters)
    (C : ℝ) (hC : 0 < C) (hprice : RestPrice D ζ C)
    (hNorm : ∀ (l : ℕ) (H : HistoryTree l),
      IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) H.original.level H.original.tree))
    (moves : List (Fin 2)) (xs : List (Factor D)) (b : ℝ) (hb : 0 < b)
    (h : Ready moves.length b xs) :
    |sourceJet A ζ moves (xs.map Factor.raw)| ≤
      (C * stepConstant D ^ moves.length * caps xs) * (b + freeBudget D) := by
  induction moves generalizing xs b with
  | nil =>
    have hsize := h.arity
    have hdegree : degrees xs = 4 := h.degree
    have hX (X : Factor D) (hX : X ∈ xs) :
        |X.raw.value ζ| ≤ X.cap * envelopeRadius C b ^ X.pairs.length := by
      have hist := h.histories X hX
      have hK : X.arity ≤ 16 := (arity_mem xs hX).trans (by simpa using hsize)
      have hlen : X.pairs.length ≤ 4 := (degrees_mem xs hX).trans (le_of_eq hdegree)
      apply X.value_bound ζ C b hC hb hlen (hNorm X.arity X.history)
      intro p hp
      have hh := hist.2.2.pair p.1 p.2 (X.distinct p hp)
      exact (hprice X.arity hist.1 hK X.history p.1 p.2 (X.distinct p hp) hh.1 hh.2.1).trans
        (mul_le_mul_of_nonneg_left hh.2.2 hC.le)
    rw [sourceJet, List.map_map]
    apply (factor_product_bound xs ζ (envelopeRadius C b) (envelopeRadius_pos hC hb).le hX).trans
    rw [hdegree, envelopeRadius_pow hC hb]
    simp only [List.length_nil, pow_zero, mul_one]
    calc
      _ = C * caps xs * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (freeBudget_nonneg D))
        (mul_nonneg hC.le (caps_nonneg xs))
  | cons color moves ih =>
    let n := moves.length
    let L := C * stepConstant D ^ n * caps xs
    let B := b + freeBudget D
    have hL : 0 ≤ L := by dsimp only [L]; positivity [hC.le, (stepConstant_pos D).le, caps_nonneg xs]
    have hB : 0 ≤ B := add_nonneg hb.le (freeBudget_nonneg D)
    have hxs : xs.length ≤ 16 := (length_le_arities _ fun X hX => (h.histories X hX).1).trans
      (Nat.le_trans (Nat.le_add_right _ _) h.arity)
    have rankAE : ∀ᵐ w ∂freeRanks D.s, GoodRank D w :=
      (ae_restrict_mem measurableSet_Ioo).and (rank_support D hzero)
    have step (pre : List (Factor D)) (X : Factor D) (post : List (Factor D))
        (hx : xs = pre ++ X :: post) :
        |sourceEvaluationFor X.raw (A X.arity X.history) (sourcePairTest D color (sourceDefect D))
          (fun ys => sourceJet A ζ moves (pre.map Factor.raw ++ ys ++ post.map Factor.raw))| ≤
          1000000 * L * B := by
      have hXmem : X ∈ xs := by rw [hx]; simp
      have hX := h.histories X hXmem
      have hk : X.arity ≤ 16 := (arity_mem xs hXmem).trans
        (Nat.le_trans (Nat.le_add_right _ _) h.arity)
      have hv : X.history.vertices+1 ≤ 40 := hX.2.1.trans' (Nat.le_add_right _ _)
      have hstate : Ready (n+1) b (pre ++ X :: post) := hx ▸ h
      let A₀ := A X.arity X.history
      let T := X.history.skeleton
      have geo : CanonicalAppendGeometry A₀ := (hA X.arity X.history hX.1).1
      let recValue := fun ys : List (RawTreeTest D) =>
        sourceJet A ζ moves (pre.map Factor.raw ++ ys ++ post.map Factor.raw)
      let F := sourcePairTest D color (sourceDefect D)
      have within (u : WithinMove X.history.vertices X.arity)
          (hu : ValidWithin (D := D) X.history u) :
          |recValue [X.raw.insert (u.apply A₀) F]| ≤ L * (B + withinCost (D := D) X.history u) := by
        let us := [X.insert (u.apply A₀) color]
        have hUp := updated_within hb.le pre X post hstate A₀ geo color u hu
        have hb' := add_pos_of_pos_of_nonneg hb (withinCost_nonneg (D := D) X.history u)
        have heq : caps (pre ++ us ++ post) = caps xs :=
          (caps_replace (by simp [us, caps, Factor.insert])).trans (congrArg caps hx.symm)
        have hi := ih (pre ++ us ++ post) _ hb' hUp
        rw [heq] at hi
        have hbud : b + withinCost (D := D) X.history u + freeBudget D =
            B + withinCost (D := D) X.history u := by dsimp only [B]; ring
        rw [hbud] at hi
        rw [← X.insert_raw]
        simpa only [List.map_append, us, List.map_cons, List.map_nil, recValue, L] using hi
      have indep (w : ℝ) (hw : GoodRank D w) :
          |recValue [X.raw, rawIndependentTest D (A₀.independent w) F]| ≤ L * (B + rankCost D w) := by
        let us := [X, independentFactor D (A₀.independent w) color]
        have hUp := updated_independent hb.le pre X post hstate A₀ geo color w hw
        have heq : caps (pre ++ us ++ post) = caps xs :=
          (caps_replace (by simp [us, caps, independentFactor])).trans (congrArg caps hx.symm)
        have hi := ih (pre ++ us ++ post) _ (add_pos hb (fourthCharge_pos D _)) hUp
        rw [heq] at hi
        have hbud : b + rankCost D w + freeBudget D = B + rankCost D w := by
          dsimp only [B]
          ring
        rw [hbud] at hi
        rw [← independent_raw]
        simpa only [List.map_append, us, List.map_cons, List.map_nil, recValue, L] using hi
      have haddr := addresses_supported hX.2.2 hX.1 hzero
      obtain ⟨hI, hInt⟩ := address_cost_bound hρ hX.2.2 hb.le hk hv
      have hfb : freeBudget D ≤ B := le_add_of_nonneg_left hb.le
      change |sourceEvaluationFor X.raw A₀ F recValue| ≤ _
      unfold sourceEvaluationFor
      refine ranked_budget D T hX.1 hk _ L B hL hB hρ hI hInt hfb ?_ ?_ ?_ ?_ ?_ ?_
      · intro i j
        by_cases he : i = j
        · simp [he, mul_nonneg hL hB]
        · simpa [he, withinCost, WithinMove.apply] using within (.oldPair i j he) trivial
      · intro i
        filter_upwards [haddr] with a ha
        exact within (.oldFresh i a) ha
      · filter_upwards [haddr] with a ha
        filter_upwards [haddr] with b hb
        have hs := within (.separate a b) ⟨ha,hb⟩
        change _ ≤ L * (B + (addrCost D T a + addrCost D T b)) at hs
        simpa only [add_assoc, WithinMove.apply] using hs
      · filter_upwards [haddr] with a ha
        exact within (.same a) ha
      · filter_upwards [haddr] with a ha
        have hmeas : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
          measurableSet_lt measurable_const
            (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
        filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae rankAE] with w hw hw'
        have hs := within (.branch a w) ⟨ha,hw',hw⟩
        change _ ≤ L * (B + (addrCost D T a + rankCost D w)) at hs
        simpa only [add_assoc, WithinMove.apply] using hs
      · exact rankAE.mono indep
    have hsum := product_rule_bound A color xs (sourceJet A ζ moves) (1000000 * L * B) step
    rw [sourceJet, abs_mul]
    have hlen : (xs.length : ℝ) ≤ 16 := by exact_mod_cast hxs
    have hsum' := hsum.trans
      (mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 1000000 * L * B))
    calc
      _ ≤ (D.β^2 + 1) * (16 * (1000000 * L * B)) :=
        mul_le_mul (incident_bound D) hsum' (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [L, B, n, List.length_cons, pow_succ, stepConstant]
        ring

open private nativePaths mem_nativePaths from SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
open private source_axis_jet_derivative source_face_left
  eqOn_iteratedDerivWithin_of_derivatives single_fork_schedule_antitone
  from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2

private theorem history_size {k : ℕ} (H : HistoryTree k) :
    H.vertices + 1 ≤ (nativePaths H.original.tree).length := by
  let paths := nativePaths H.original.tree
  let f (i : Fin paths.length) : Fin (H.vertices+1) :=
    (H.contraction.point (paths.get i)).1
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨p, j, hj, hp⟩ := H.contraction.onto i
    have hmem : p ∈ paths := (mem_nativePaths H.original.tree p).2 ⟨j,hj⟩
    obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem
    exact ⟨a, (congrArg (fun p => (H.contraction.point p).1) ha).trans (congrArg Prod.fst hp)⟩
  simpa using Fintype.card_le_of_surjective f surj

private theorem price_original {D : Trial} {p q : Level} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) {b : ℝ} (hp : Paid D b p) (hq : Paid D b q)
    (hVertex : ∀ j, H.original.level j = 0 ∨ H.original.level j = 1 ∨
      H.original.level j = p ∨ H.original.level j = q)
    (hPair : ∀ i j, i ≠ j → pairMeet H.original (i,j) = p ∨ pairMeet H.original (i,j) = q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    Priced D b H := by
  refine ⟨?_, ?_, Or.inr (shared_stem H hk fun i j hn => ?_)⟩
  · intro i j h
    by_contra hn
    have htop := (meet_at_one H i j).2 h
    rcases hPair i j hn with he | he
    · exact hp.2.1 (he.symm.trans htop)
    · exact hq.2.1 (he.symm.trans htop)
  · intro i hi htop
    obtain ⟨path, j, hj, hloc⟩ := H.contraction.onto i
    have he := (H.contraction.location _ _ hj).2
    rw [hloc] at he
    change H.skeleton.level i = _ at he
    rw [he] at htop ⊢
    rcases hVertex j with h0 | h1 | hP | hQ
    · exact ((level_ne_zero hi).ne' (he.trans h0)).elim
    · exact (htop h1).elim
    · exact hP.symm ▸ hp
    · exact hQ.symm ▸ hq
  · rcases hPair i j hn with e | e
    · exact e.trans_ne hp0
    · exact e.trans_ne hq0

private def startFactor {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : SourceTest D k) (b : ℝ) (hb : 0 ≤ b) (hF : ∀ σ, |F σ| ≤ b) : Factor D :=
  ⟨k, H, F, b, hb, hF, [], by simp⟩

private theorem initial_jet {D : Trial} (A : SourceChoices D)
    (prescribed : PrescribedHistoryExistenceStatement) (tag : MarkedTest) (p q : Level)
    (horig : activeOriginalDomain D tag p q) :
    ∃ fs gs : List (Factor D),
      Ready 4 (fourthCharge D p + fourthCharge D q) fs ∧
      Ready 4 (fourthCharge D p + fourthCharge D q) gs ∧
      caps fs + caps gs ≤ 4 * taylorProtectedRate D tag ∧
      ∀ x, activePureRow D tag p q x =
        activeRowRawJet A x 0 (fs.map Factor.raw) (gs.map Factor.raw) [] := by
  let b := fourthCharge D p + fourthCharge D q
  have supports (z : Level) (hz : prescribedOriginal D z) (h : fourthCharge D z ≤ b) :
      Paid D b z ∧ z ≠ 0 :=
    ⟨⟨hz.2, fun e => hz.1.2.ne (congrArg Subtype.val e), h⟩,
      fun e => hz.1.1.ne' (congrArg Subtype.val e)⟩
  cases tag with
  | oneOriginal =>
    obtain ⟨hp, hp0⟩ := supports p horig (le_add_of_nonneg_right (fourthCharge_pos D q).le)
    let G : OriginalTree 2 := ⟨2, singleForkTree, singleForkSchedule p,
      ⟨single_fork_schedule_antitone p, rfl, rfl⟩, singleForkLabels⟩
    obtain ⟨H, hH, _⟩ := prescribed 2 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    have hsize := history_size H
    have hvc : H.vertices+1+4*4 ≤ 40 := by
      rw [hH] at hsize
      change H.vertices+1 ≤ (nativePaths singleForkTree).length at hsize
      norm_num [nativePaths, singleForkTree] at hsize
      omega
    have pricedH : Priced D b H := by
      apply price_original H (by decide) hp hp ?_ ?_ hp0 hp0
      · intro j
        rw [hH]
        change singleForkSchedule p j = 0 ∨ singleForkSchedule p j = 1 ∨
          singleForkSchedule p j = p ∨ singleForkSchedule p j = p
        obtain rfl | rfl | j := j <;> simp [singleForkSchedule]
      · intro i j hne
        rw [hH]
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact Or.inl rfl
    let E : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    have hE (σ) : |E σ| = 1 := by dsimp only [E]; rw [abs_mul, probe_abs, probe_abs, mul_one]
    let X := startFactor H E 1 zero_le_one (fun σ => (hE σ).le)
    let Y := startFactor (D := D) H (fun _ => 0) 0 le_rfl (fun _ => by simp)
    have ready (Z : Factor D) (hZ : Z = X ∨ Z = Y) : Ready 4 b [Z] := by
      rcases hZ with rfl | rfl <;>
        refine ⟨by change 2 + 2*4 ≤ 16; decide, rfl, ?_⟩ <;>
        intro T hT <;> obtain rfl := List.mem_singleton.mp hT <;>
        exact ⟨by change 0 < 2; decide, hvc, pricedH⟩
    refine ⟨[X], [Y], ready X (Or.inl rfl), ready Y (Or.inr rfl), ?_, ?_⟩
    · norm_num [caps, X, Y, startFactor, taylorProtectedRate]
    · intro t
      have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
          singleForkSchedule p := by
        funext j
        obtain rfl | rfl | j := j <;> rfl
      simp only [activePureRow, activeRowValue, probeTest, hs, activeRowRawJet, sourceJet,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value,
        X, Y, startFactor, Factor.raw, hH]
      simp only [originalTestValue, integral_zero, sub_zero]
      rfl
  | protectedPair =>
    obtain ⟨hp, hp0⟩ := supports p horig.1 (le_add_of_nonneg_right (fourthCharge_pos D q).le)
    obtain ⟨hq, hq0⟩ := supports q horig.2.1 (le_add_of_nonneg_left (fourthCharge_pos D p).le)
    let G : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule p q,
      ⟨(Marked.protectedSchedule_antitone_iff _ _).2 horig.2.2, rfl, rfl⟩, protectedLabels⟩
    obtain ⟨H, hH, _⟩ := prescribed 4 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    have hsize := history_size H
    have hvc : H.vertices+1+4*4 ≤ 40 := by
      rw [hH] at hsize
      change H.vertices+1 ≤ (nativePaths protectedTree).length at hsize
      norm_num [nativePaths, protectedTree] at hsize
      omega
    have pricedH : Priced D b H := by
      apply price_original H (by decide) hp hq ?_ ?_ hp0 hq0
      · intro j
        rw [hH]
        change protectedSchedule p q j = 0 ∨ protectedSchedule p q j = 1 ∨
          protectedSchedule p q j = p ∨ protectedSchedule p q j = q
        obtain rfl | rfl | rfl | j := j <;> simp [protectedSchedule]
      · intro i j hne
        rw [hH]
        fin_cases i <;> fin_cases j <;>
          first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    let E : SourceTest D 4 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    let F : SourceTest D 4 := fun σ => rawProtectedTest D q false (σ 2) (σ 3)
    have hE (σ) : |E σ| = 1 := by dsimp only [E]; rw [abs_mul, probe_abs, probe_abs, mul_one]
    have wpos : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hF (σ) : |F σ| ≤ 2 * endpointWidth D.N := rawProtectedTest_abs_le D q false (σ 2) (σ 3)
    let S := startFactor H E 1 zero_le_one (fun σ => (hE σ).le)
    let T := startFactor H F (2 * endpointWidth D.N) (by positivity) hF
    let X := startFactor H (fun σ => E σ * F σ) (2 * endpointWidth D.N) (by positivity)
      (fun σ => by rw [abs_mul, hE, one_mul]; exact hF σ)
    have readyPrime : Ready 4 b [X] := by
      refine ⟨by change 4 + 2*4 ≤ 16; decide, rfl, ?_⟩
      intro Y hY
      obtain rfl := List.mem_singleton.mp hY
      exact ⟨by change 0 < 4; decide, hvc, pricedH⟩
    have readyPair : Ready 4 b [S,T] := by
      refine ⟨by change 4 + 4 + 2*4 ≤ 16; decide, rfl, ?_⟩
      intro Y hY
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with rfl | rfl <;> exact ⟨by change 0 < 4; decide, hvc, pricedH⟩
    refine ⟨[X], [S,T], readyPrime, readyPair, ?_, ?_⟩
    · simp only [caps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        one_mul, X, T, S, startFactor, taylorProtectedRate]
      linarith
    · intro x
      simp only [activeRowRawJet, sourceJet, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, RawTreeTest.value, X, S, T, startFactor, Factor.raw, hH]
      rfl

private theorem pure_from_jet {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (tag : MarkedTest) (p q : Level)
    (fs gs : List (Factor D)) {b : ℝ} (hfs : Ready 4 b fs) (hgs : Ready 4 b gs)
    (hr : ∀ x, activePureRow D tag p q x =
      activeRowRawJet A x 0 (fs.map Factor.raw) (gs.map Factor.raw) []) :
    ∀ t ∈ Icc (0 : ℝ) 1, taylorFourthKernelV2 D tag p q t 0 =
      activeRowRawJet A t 0 (fs.map Factor.raw) (gs.map Factor.raw) [0,0,0,0] := by
  let R (n : ℕ) (t : ℝ) := activeRowRawJet A t 0 (fs.map Factor.raw) (gs.map Factor.raw)
    (List.replicate n 0)
  have positive (xs : List (Factor D)) (hs : Ready 4 b xs) (X : RawTreeTest D)
      (hX : X ∈ xs.map Factor.raw) : 0 < X.arity := by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    exact (hs.histories Y hY).1
  have he : EqOn (iteratedDerivWithin 4 (activePureRow D tag p q) (Icc (0 : ℝ) 1))
      (R 4) (Icc 0 1) := by
    apply eqOn_iteratedDerivWithin_of_derivatives R 4 (fun t _ => hr t)
    intro n hn t ht
    let m := List.replicate n (0 : Fin 2)
    have hm : m.length < 4 := by simpa [m] using hn
    have d₁ := source_axis_jet_derivative jets domain hA _ (positive fs hfs) m hm (sourceFace 0 0) 0 ht
    have d₂ := source_axis_jet_derivative jets domain hA _ (positive gs hgs) m hm (sourceFace 0 0) 0 ht
    simp only [source_face_left] at d₁ d₂
    dsimp only [R, activeRowRawJet]
    rw [List.replicate_succ']
    exact d₁.sub d₂
  exact he

end Jet

open Jet

public theorem main :
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.RawPositiveComparisonV2Statement →
    SKUpper.RawNormalizationStatement →
    SKUpper.TaylorFourthPureNativeCellsV2Statement := by
  intro appends jets raw normal
  apply pureNativeCells_of_charge_bound
  intro β hβ
  obtain ⟨C, hC, htransport⟩ := uniform_rest_price raw β hβ 16
  let scale := 16000000 * (β^2 + 1)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  refine ⟨4 * C * scale^4, by positivity, ?_⟩
  intro D K trial hβD domain tag p q hOrig t ht
  obtain ⟨A, hA⟩ := appends.2 D K trial domain
  obtain ⟨fs, gs, hfs, hgs, hclip, hrow⟩ := initial_jet A appends.1 tag p q hOrig
  let ζ := sourceFace t 0
  let b := fourthCharge D p + fourthCharge D q
  have hb : 0 < b := add_pos (fourthCharge_pos D p) (fourthCharge_pos D q)
  have hρ := positive_time domain
  have hzero := TerminalMass.no_terminal domain
  have hNorm (l : ℕ) (H : HistoryTree l) :
      IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) H.original.level H.original.tree) :=
    (normal D K trial domain.2.1 domain.2.2 ζ).2 _ _ _ H.original.schedule.2.1
      H.original.schedule.1 H.original.schedule.2.2
  have hRest : RestPrice D ζ C := by
    intro l hl hk H i j hne q hq hqt
    exact htransport D K trial hβD domain l hl hk H ζ i j hne hq hqt
  have hf := jet_budget hρ hzero A hA ζ C hC hRest hNorm [0,0,0,0] fs b hb hfs
  have hg := jet_budget hρ hzero A hA ζ C hC hRest hNorm [0,0,0,0] gs b hb hgs
  have hcoef : stepConstant D = scale := by unfold stepConstant scale; rw [hβD]
  simp only [List.length_cons, List.length_nil, hcoef] at hf hg
  rw [pure_from_jet domain jets hA tag p q fs gs hfs hgs hrow t ht]
  change |sourceJet A ζ [0,0,0,0] (fs.map Factor.raw) -
    sourceJet A ζ [0,0,0,0] (gs.map Factor.raw)| ≤
      4 * C * scale^4 * taylorProtectedRate D tag * (b + freeBudget D)
  calc
    _ ≤ C * scale^4 * caps fs * (b + freeBudget D) + C * scale^4 * caps gs * (b + freeBudget D) :=
      (abs_sub _ _).trans (add_le_add hf hg)
    _ = C * scale^4 * (caps fs + caps gs) * (b + freeBudget D) := by ring
    _ ≤ C * scale^4 * (4 * taylorProtectedRate D tag) * (b + freeBudget D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclip (by positivity))
        (add_nonneg hb.le (freeBudget_nonneg D))
    _ = _ := by ring

end W.K_III_3_2_pure_native_cells_0cdbbbf7af2b
end SKUpper
