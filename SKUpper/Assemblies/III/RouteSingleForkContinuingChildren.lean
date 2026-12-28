module
public import SKUpper.Assemblies.III.RouteSingleForkFinalReadout
public import SKUpper.Assemblies.III.RouteSingleForkNativeAmplitude
public import SKUpper.Assemblies.III.RouteSingleForkClockTies
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.RouteSingleForkFinalReadout
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.III.RouteSingleForkScheduledRanks
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route

open Marked.NativeSchedule
open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3
open private forkMark_singleton forkSkeleton_shape
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private keeps_pairMeet keeps_level located_level from SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
open private joinedAppend from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private terminalAbove from SKUpper.Assemblies.III.CrossedReuseRanks
open private finalFiberAt_eq_lift from SKUpper.Assemblies.III.RouteSingleForkFinalReadout
open private row_coefficient_ne legalMove_iff_reserved from SKUpper.Assemblies.III.RouteSingleForkScheduledRanks
open private legal_of_moveWeight_ne from SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4

private theorem meetLevel_three_lower {d : ℕ} (T : FiniteTerminalGenealogy d)
    (clock : ℕ → Level) (hclock : Antitone clock) (a b c : SpinAddress T) :
    min (meetLevel clock a b) (meetLevel clock b c) ≤ meetLevel clock a c := by
  induction T with
  | leaf =>
    exact min_le_left _ _
  | advance U ih => exact ih a b c
  | @fork d U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · exact ihU a b c
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hclock (observationCommonLevel_le_depthV3 U a c))
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (hclock (observationCommonLevel_le_depthV3 V a c))
    · exact min_le_right _ _
    · exact ihV a b c

theorem pairMeet_three_lower {k : ℕ} (G : OriginalTree k) (a b c : Fin k) :
    min (pairMeet G (a,b)) (pairMeet G (b,c)) ≤ pairMeet G (a,c) :=
  meetLevel_three_lower G.tree G.level G.schedule.1 (G.labels a) (G.labels b) (G.labels c)

private theorem pairMeet_flip {k : ℕ} (G : OriginalTree k) (a b : Fin k) :
    pairMeet G (a,b) = pairMeet G (b,a) := Marked.meetLevel_commV3 _ _ _ _

private theorem pairMeet_diag {k : ℕ} (G : OriginalTree k) (a : Fin k) :
    pairMeet G (a,a) = 1 := by
  rw [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]

theorem pairMeet_eq_lower {k : ℕ} (G : OriginalTree k) {a b c : Fin k}
    (h : pairMeet G (a,b) < pairMeet G (b,c)) :
    pairMeet G (a,c) = pairMeet G (a,b) := by
  have hl := pairMeet_three_lower G a b c
  rw [min_eq_left h.le] at hl
  have hr := pairMeet_three_lower G a c b
  rw [pairMeet_flip G c b] at hr
  exact (le_of_not_gt fun hh => (lt_min hh h).not_ge hr).antisymm hl

def continuesAtOriginalFork {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level)
    (i : Fin X.arity) : Prop :=
  q ≤ pairMeet X.history.original (i,X.original 0)

def sameContinuingChild {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level)
    (i j : Fin X.arity) : Prop :=
  q < pairMeet X.history.original (i,j)

theorem sameContinuingChild_symm {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level)
    {i j : Fin X.arity} (h : sameContinuingChild X q i j) : sameContinuingChild X q j i := by
  unfold sameContinuingChild at *
  rwa [pairMeet_flip]

theorem sameContinuingChild_trans {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level)
    {i j k : Fin X.arity} (h₁ : sameContinuingChild X q i j) (h₂ : sameContinuingChild X q j k) :
    sameContinuingChild X q i k :=
  (lt_min h₁ h₂).trans_le (pairMeet_three_lower X.history.original i j k)

theorem testedPair_one_child {H : HistoryTree 2} (X : ConnectedSummand H) {q : Level}
    (ab : Fin X.arity × Fin X.arity) (h : pairMeet X.history.original ab ≠ q)
    (ha : continuesAtOriginalFork X q ab.1) (hb : continuesAtOriginalFork X q ab.2) :
    sameContinuingChild X q ab.1 ab.2 := by
  let G := X.history.original
  have hm := pairMeet_three_lower G ab.1 (X.original 0) ab.2
  rw [pairMeet_flip G (X.original 0) ab.2] at hm
  exact lt_of_le_of_ne ((le_min ha hb).trans hm) h.symm

theorem original_children_contact {H : HistoryTree 2} (X : ConnectedSummand H) {q : Level}
    (h0 : pairMeet X.history.original (X.original 0,X.original 1) = q)
    {i j : Fin X.arity} (hi : sameContinuingChild X q i (X.original 0))
    (hj : sameContinuingChild X q j (X.original 1)) :
    pairMeet X.history.original (i,j) = q := by
  let G := X.history.original
  have hi' : pairMeet G (X.original 1,X.original 0) < pairMeet G (X.original 0,i) := by
    rw [pairMeet_flip G (X.original 1) (X.original 0),h0,pairMeet_flip G (X.original 0) i]
    exact hi
  have hm := pairMeet_eq_lower G hi'
  rw [pairMeet_flip G (X.original 1) i,
    pairMeet_flip G (X.original 1) (X.original 0),h0] at hm
  have hj' : pairMeet G (i,X.original 1) < pairMeet G (X.original 1,j) := by
    rw [hm,pairMeet_flip G (X.original 1) j]
    exact hj
  exact (pairMeet_eq_lower G hj').trans hm

structure FourContinuingChildren {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level) where
  representative : Fin 4 → Fin X.arity
  old₀ : representative 0 = X.original 0
  old₁ : representative 1 = X.original 1
  continuing : ∀ j, continuesAtOriginalFork X q (representative j)
  covers : ∀ i, continuesAtOriginalFork X q i → ∃ j, sameContinuingChild X q i (representative j)

private theorem pair_role_representative {H : HistoryTree 2} (X : ConnectedSummand H) {q : Level}
    (hTop : q < 1) (ab : Fin X.arity × Fin X.arity)
    (h : pairMeet X.history.original ab ≠ q) :
    ∃ r, continuesAtOriginalFork X q r ∧
      ∀ i, (i = ab.1 ∨ i = ab.2) → continuesAtOriginalFork X q i → sameContinuingChild X q i r := by
  by_cases ha : continuesAtOriginalFork X q ab.1
  · refine ⟨ab.1,ha,?_⟩
    intro i hi hc
    rcases hi with rfl | rfl
    · unfold sameContinuingChild
      rwa [pairMeet_diag]
    · exact sameContinuingChild_symm X q (testedPair_one_child X ab h ha hc)
  · by_cases hb : continuesAtOriginalFork X q ab.2
    · refine ⟨ab.2,hb,?_⟩
      intro i hi hc
      rcases hi with rfl | rfl
      · exact (ha hc).elim
      · unfold sameContinuingChild
        rwa [pairMeet_diag]
    · refine ⟨X.original 0,?_,?_⟩
      · unfold continuesAtOriginalFork
        rw [pairMeet_diag]
        exact hTop.le
      · rintro i (rfl | rfl) hc
        · exact (ha hc).elim
        · exact (hb hc).elim

theorem fourContinuingChildren_of_roles {H : HistoryTree 2} (X : ConnectedSummand H)
    {q : Level} (hTop : q < 1)
    (hOrig : pairMeet X.history.original (X.original 0,X.original 1) = q)
    (h₁ : pairMeet X.history.original X.first ≠ q)
    (h₂ : pairMeet X.history.original X.second ≠ q)
    (allRoles : ∀ i, i = X.original 0 ∨ i = X.original 1 ∨
      (i = X.first.1 ∨ i = X.first.2) ∨ (i = X.second.1 ∨ i = X.second.2)) :
    Nonempty (FourContinuingChildren X q) := by
  obtain ⟨r₁,ha,h₁r⟩ := pair_role_representative X hTop X.first h₁
  obtain ⟨r₂,hb,h₂r⟩ := pair_role_representative X hTop X.second h₂
  let r : Fin 4 → Fin X.arity := ![X.original 0,X.original 1,r₁,r₂]
  refine ⟨⟨r,rfl,rfl,?_,?_⟩⟩
  · intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · change q ≤ pairMeet X.history.original (X.original 0,X.original 0)
      rw [pairMeet_diag]
      exact hTop.le
    · change q ≤ pairMeet X.history.original (X.original 1,X.original 0)
      rw [pairMeet_flip,hOrig]
    · exact ha
    · exact hb
  · intro i hi
    rcases allRoles i with rfl | rfl | h | h
    · exact ⟨0,by unfold sameContinuingChild; rw [show r 0 = X.original 0 from rfl,pairMeet_diag]; exact hTop⟩
    · exact ⟨1,by unfold sameContinuingChild; rw [show r 1 = X.original 1 from rfl,pairMeet_diag]; exact hTop⟩
    · exact ⟨2,h₁r i h hi⟩
    · exact ⟨3,h₂r i h hi⟩

theorem FourContinuingChildren.numbering {H : HistoryTree 2} {X : ConnectedSummand H} {q : Level}
    (cover : FourContinuingChildren X q) (hTop : q < 1) :
    ∃ slot : {i : Fin X.arity // continuesAtOriginalFork X q i} → Fin 4,
      ∀ i j, slot i = slot j ↔ sameContinuingChild X q i.val j.val := by
  let T := {i : Fin X.arity // continuesAtOriginalFork X q i}
  let R : Setoid T :=
    ⟨fun i j => sameContinuingChild X q i.val j.val,
      fun i => by unfold sameContinuingChild; rwa [pairMeet_diag],
      fun h => sameContinuingChild_symm X q h,
      fun h₁ h₂ => sameContinuingChild_trans X q h₁ h₂⟩
  let slotFor (i : T) : Fin 4 := (cover.covers i.val i.property).choose
  have he (i : T) : sameContinuingChild X q i.val (cover.representative (slotFor i)) :=
    (cover.covers i.val i.property).choose_spec
  let f : Fin 4 → Quotient R := fun j => Quotient.mk R ⟨cover.representative j,cover.continuing j⟩
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    exact ⟨slotFor i,Quotient.sound (sameContinuingChild_symm X q (he i))⟩
  let _ : Fintype (Quotient R) := Fintype.ofSurjective f hsurj
  have hcard := Fintype.card_le_of_surjective f hsurj
  let e : Quotient R ↪ Fin 4 := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hcard))
  refine ⟨fun i => e (Quotient.mk R i),?_⟩
  intro i j
  exact ⟨fun h => Quotient.exact (e.injective h), fun h => congrArg e (Quotient.sound h)⟩

private theorem joinedRoles_exhaustive {H : HistoryTree 2}
    (U : AddressedAppend H) (V : AddressedAppend U.after) :
    let X := joinedAppend U V
    ∀ i, i = X.original 0 ∨ i = X.original 1 ∨
      (i = X.first.1 ∨ i = X.first.2) ∨ (i = X.second.1 ∨ i = X.second.2) := by
  intro X i
  rcases V.exhaustive i with ⟨j,rfl⟩ | rfl | rfl
  · rcases U.exhaustive j with ⟨k,rfl⟩ | rfl | rfl
    · have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

variable {D : Trial} {choices : SourceChoices D}
  (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem singleForkFinalSummand_roles (p : J.secondFiber) :
    let X := singleForkFinalSummand J p
    ∀ i, i = X.original 0 ∨ i = X.original 1 ∨
      (i = X.first.1 ∨ i = X.first.2) ∨ (i = X.second.1 ∨ i = X.second.2) :=
  joinedRoles_exhaustive (J.firstCell.append p.val.1) (J.secondCell.append p)

theorem singleForkFinal_originalMeet (w v : ℝ × ℝ) {q : SingleForkExterior}
    (hq : q ∈ singleForkScheduledClockCell J w v) :
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    pairMeet X.history.original (X.original 0,X.original 1) = q.val := by
  intro X
  let p := singleForkFinalFiberAt J w v q
  let q' := p.val.1.val.1
  let U := J.firstCell.append p.val.1
  let V := J.secondCell.append p
  have eq : q' = q := congrArg (fun x : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ) => x.1.1)
    (singleForkFinalFiberAt_flatten J w v hq)
  have hSeed : pairMeet (singleForkFamily.history q').original (0,1) = q'.val := by
    obtain ⟨_,hOrig⟩ := singleFork_original q'
    rw [hOrig]
    rfl
  exact ((keeps_pairMeet V (U.keep.spin 0) (U.keep.spin 1)).trans
    ((keeps_pairMeet U 0 1).trans hSeed)).trans (congrArg Subtype.val eq)

private def testedMeetPair {H : HistoryTree 2} (X : ConnectedSummand H) : Level × Level :=
  (pairMeet X.history.original X.first, pairMeet X.history.original X.second)

private theorem testedMeetPair_of_heq {H : HistoryTree 2} {U U' : AddressedAppend H}
    {V : AddressedAppend U.after} {V' : AddressedAppend U'.after}
    (h₁ : U = U') (h₂ : HEq V V') :
    testedMeetPair (joinedAppend U V) = testedMeetPair (joinedAppend U' V') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem singleForkFinal_payingMeetLevels (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (q : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J q.val
      (reservedRankAppendV4 _ _ (x,y)) ≠ 0) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let t := reservedRankAppendV4 J.shapeKey.1.rankCount J.shapeKey.2.rankCount (x,y)
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    ((q,w),v) ∈ J.occupied ∧ q ∈ singleForkScheduledClockCell J w v ∧
      ∃ i j : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
        pairMeet X.history.original X.first = freeQuantile D (t i) ∧
        pairMeet X.history.original X.second = freeQuantile D (t j) := by
  intro w v t X
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 t
  have ez : z = ((q,w),v) := shapePoint_append _ _ _ _ _
  have hz : z ∈ J.occupied := by
    by_contra hn
    apply hpay
    have hoff : z ∉ (J.row g).occupied := hn
    have hq : q.val ∈ physicalInterior := q.property
    simp only [singleForkScheduledFlatPayoff,dite_eq_left hq]
    change sourcePrefactor D false * J.payoff g (singleForkScheduledBothFreshReadout choices g) z = 0
    unfold Marked.NativeSchedule.RowIndex.payoff
    rw [indicator_of_notMem hoff,mul_zero]
  let p := J.lift ⟨z,hz⟩
  have hp := J.lift_support ⟨z,hz⟩
  have hq : q ∈ singleForkScheduledClockCell J w v := ⟨p,(J.flatten_lift ⟨z,hz⟩).trans ez⟩
  refine ⟨ez ▸ hz,hq,?_⟩
  rcases singleForkNativeFixedRankNames g J with hzero | ⟨i,j,hn⟩
  · exact (hpay (hzero _ _)).elim
  let A := (singleForkScheduledChoice choices g q).val
  let u := (J.row g).firstMove q z.1.2
  let v' := (J.row g).secondMove q z.1.2 z.2
  let Y := A.summand u v'
  obtain ⟨h₁,h₂⟩ := hn q t hpay
  obtain ⟨i',ei,_,hmi⟩ := singleForkScheduledOriginAtRank J g q t hz Y.first h₁
  obtain ⟨j',ej,_,hmj⟩ := singleForkScheduledOriginAtRank J g q t hz Y.second h₂
  have hi : i' = i := singleForkRowRankName_injective J ei
  have hj : j' = j := singleForkRowRankName_injective J ej
  rw [hi] at hmi
  rw [hj] at hmj
  have hFinal : singleForkFinalFiberAt J w v q = p := by
    have hz' : ((q,w),v) ∈ J.occupied := ez ▸ hz
    have he := finalFiberAt_eq_lift J w v q hz'
    exact he.trans (congrArg J.lift (Subtype.ext ez.symm))
  have hm : testedMeetPair Y = testedMeetPair X := by
    let read (s : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
      testedMeetPair ((singleForkScheduledChoice choices g s.1.1).val.summand
        ((J.row g).firstMove s.1.1 s.1.2)
        ((J.row g).secondMove s.1.1 s.1.2 s.2))
    change read z = testedMeetPair (singleForkFinalSummand J (singleForkFinalFiberAt J w v q))
    rw [hFinal,← show J.flatten p = z from J.flatten_lift ⟨z,hz⟩]
    exact testedMeetPair_of_heq (J.row_firstAppend_flatten g p hp.1)
      (J.row_secondAppend_flatten g p hp.1 hp.2.1)
  exact ⟨i,j,(congrArg Prod.fst hm).symm.trans hmi,(congrArg Prod.snd hm).symm.trans hmj⟩

theorem singleForkFinal_payingFourChildren (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (q : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J q.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      q.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    pairMeet X.history.original X.first ≠ q.val ∧
      pairMeet X.history.original X.second ≠ q.val ∧
      Nonempty (FourContinuingChildren X q.val) := by
  intro w v X
  obtain ⟨_,hq,i,j,hi,hj⟩ := singleForkFinal_payingMeetLevels J g x y q hpay
  have ht₁ : pairMeet X.history.original X.first ≠ q.val := hi.trans_ne (strict i).symm
  have ht₂ : pairMeet X.history.original X.second ≠ q.val := hj.trans_ne (strict j).symm
  exact ⟨ht₁,ht₂,fourContinuingChildren_of_roles X q.property.2
    (singleForkFinal_originalMeet J w v hq) ht₁ ht₂ (singleForkFinalSummand_roles J _)⟩

theorem continuesAtOriginalFork_iff_ancestry {H : HistoryTree 2} (X : ConnectedSummand H)
    {q : Level} (hOrig : pairMeet X.history.original (X.original 0,X.original 1) = q)
    (i : Fin X.arity) :
    continuesAtOriginalFork X q i ↔ onAncestry X.history.skeleton
      (X.history.testedVertex (X.original 0,X.original 1)) (X.history.skeleton.terminal i) := by
  let H' := X.history
  let T := H'.skeleton
  let a := (commonPoint H' (X.original 0) (X.original 1)).1
  let b := (commonPoint H' i (X.original 0)).1
  have hA : T.level a = q := (testedVertex_level H' (X.original 0,X.original 1)).trans hOrig
  have hB : T.level b = pairMeet H'.original (i,X.original 0) :=
    testedVertex_level H' (i,X.original 0)
  have ha := (commonPoint_ancestry H' (X.original 0) (X.original 1)).1
  have hb := commonPoint_ancestry H' i (X.original 0)
  change q ≤ pairMeet H'.original (i,X.original 0) ↔ onAncestry T a (T.terminal i)
  constructor
  · intro h
    have hab : onAncestry T a b := by
      rcases ancestry_comparable ha hb.2 with hab | hba
      · exact hab
      · by_cases eq : b = a
        · rw [eq]; exact anc_refl T a
        · have ht := ancestry_level_lt hba eq
          change T.level b < T.level a at ht
          rw [hA,hB] at ht
          exact (ht.not_ge h).elim
    exact anc_trans T hab hb.1
  · intro h
    have hh := commonPoint_max H' h ha
    rw [commonPoint_time] at hh
    exact hA ▸ hh

theorem FourContinuingChildren.nativeNumbering {H : HistoryTree 2}
    {X : ConnectedSummand H} {q : Level} (cover : FourContinuingChildren X q)
    (hTop : q < 1) (hOrig : pairMeet X.history.original (X.original 0,X.original 1) = q) :
    let a := X.history.testedVertex (X.original 0,X.original 1)
    Nonempty ({i : Fin (X.history.vertices+1) // X.history.skeleton.parent i = a ∧ i ≠ a} ↪ Fin 4) := by
  intro a
  let J := X.history
  let T := J.skeleton
  let C := {i : Fin (J.vertices+1) // T.parent i = a ∧ i ≠ a}
  have hA : T.level a = q := (testedVertex_level J _).trans hOrig
  have strictChild (c : C) : q < T.level c.val := by
    have hn : c.val ≠ 0 := by
      intro h
      have hp := c.property.1
      rw [h,T.rootParent] at hp
      exact c.property.2 (h.trans hp)
    have hp := (T.parentEarlier c.val hn).2
    rwa [c.property.1,hA] at hp
  let leaf (c : C) := (terminalAbove T c.val).choose
  have leafAbove (c : C) : onAncestry T c.val (T.terminal (leaf c)) :=
    (terminalAbove T c.val).choose_spec
  have active (c : C) : continuesAtOriginalFork X q (leaf c) := by
    have hp : onAncestry T a c.val := by
      exact (congrArg (fun v : Fin (J.vertices+1) => onAncestry T v c.val) c.property.1).mp
        (anc_parent T c.val)
    exact (continuesAtOriginalFork_iff_ancestry X hOrig _).2 (anc_trans T hp (leafAbove c))
  obtain ⟨slot,number⟩ := cover.numbering hTop
  let f (c : C) := slot ⟨leaf c,active c⟩
  refine ⟨⟨f,?_⟩⟩
  intro c d h
  have hmeet := (number ⟨leaf c,active c⟩ ⟨leaf d,active d⟩).1 h
  let b := (commonPoint J (leaf c) (leaf d)).1
  have hb : q < T.level b := by
    have he : T.level b = pairMeet J.original (leaf c,leaf d) :=
      testedVertex_level J (leaf c,leaf d)
    rw [he]
    exact hmeet
  have hLeaves := commonPoint_ancestry J (leaf c) (leaf d)
  have toward (e : C) (h : onAncestry T b (T.terminal (leaf e))) : onAncestry T e.val b := by
    rcases ancestry_comparable (leafAbove e) h with h' | h'
    · exact h'
    · rcases anc_step T h' with hEq | hParent
      · rw [hEq]; exact anc_refl T e.val
      · rw [e.property.1] at hParent
        have hle := anc_levels T hParent
        rw [hA] at hle
        exact (hb.not_ge hle).elim
  apply Subtype.ext
  rcases ancestry_comparable (toward c hLeaves.1) (toward d hLeaves.2) with hcd | hdc
  · rcases anc_step T hcd with he | hp
    · exact he
    · rw [d.property.1] at hp
      have hle := anc_levels T hp
      rw [hA] at hle
      exact ((strictChild c).not_ge hle).elim
  · rcases anc_step T hdc with he | hp
    · exact he.symm
    · rw [c.property.1] at hp
      have hle := anc_levels T hp
      rw [hA] at hle
      exact ((strictChild d).not_ge hle).elim

theorem singleForkFinal_nativeFourChildren (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (q : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J q.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      q.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let X := singleForkFinalSummand J
      (singleForkFinalFiberAt J (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y) q)
    let a := X.history.testedVertex (X.original 0,X.original 1)
    Nonempty ({i : Fin (X.history.vertices+1) // X.history.skeleton.parent i = a ∧ i ≠ a} ↪ Fin 4) := by
  intro X a
  have hq := (singleForkFinal_payingMeetLevels J g x y q hpay).2.1
  obtain ⟨_,_,⟨cover⟩⟩ := singleForkFinal_payingFourChildren J g x y q hpay strict
  exact cover.nativeNumbering q.property.2 (singleForkFinal_originalMeet J _ _ hq)

theorem singleForkFinalMeet_comparison (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (w v : ℝ × ℝ) {a b : SingleForkExterior}
    (ha : a ∈ singleForkScheduledClockCell J w v) (hb : b ∈ singleForkScheduledClockCell J w v)
    (i j k l : Fin J.secondCell.template.arity) :
    let A := (singleForkFinalSummand J (singleForkFinalFiberAt J w v a)).history.original
    let B := (singleForkFinalSummand J (singleForkFinalFiberAt J w v b)).history.original
    pairMeet A (i,j) ≤ pairMeet A (k,l) ↔ pairMeet B (i,j) ≤ pairMeet B (k,l) := by
  intro A B
  let H := J.secondCell.template.after
  let t₁ := H.testedVertex (i,j)
  let t₂ := H.testedVertex (k,l)
  let p (q : SingleForkExterior) := singleForkFinalFiberAt J w v q
  have meetAt (q : SingleForkExterior) (r s : Fin J.secondCell.template.arity) :
      ((J.secondCell.output.history (p q)).skeleton.level (H.testedVertex (r,s))) =
        pairMeet (singleForkFinalSummand J (p q)).history.original (r,s) := by
    change J.secondCell.relevel (p q) (H.skeleton.level (H.testedVertex (r,s))) =
      J.secondCell.relevel (p q) (pairMeet H.original (r,s))
    exact congrArg (J.secondCell.relevel (p q)) (testedVertex_level H (r,s))
  have hc := singleForkFinalVertex_comparison J w v g nonempty t₁ t₂ ha hb
  change (J.secondCell.output.history (p a)).skeleton.level (H.testedVertex (i,j)) ≤
      (J.secondCell.output.history (p a)).skeleton.level (H.testedVertex (k,l)) ↔
        (J.secondCell.output.history (p b)).skeleton.level (H.testedVertex (i,j)) ≤
          (J.secondCell.output.history (p b)).skeleton.level (H.testedVertex (k,l)) at hc
  rw [meetAt a,meetAt a,meetAt b,meetAt b] at hc
  exact hc

theorem singleForkFinal_fourChildSlotsOn (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let X := fun q => singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    ∃ slot : Fin J.secondCell.template.arity → Fin 4,
      ∀ q ∈ singleForkScheduledClockCell J w v,
        (∀ i, continuesAtOriginalFork (X q) q.val i ↔ continuesAtOriginalFork (X a) a.val i) ∧
        ∀ i j, continuesAtOriginalFork (X q) q.val i → continuesAtOriginalFork (X q) q.val j →
          (slot i = slot j ↔ sameContinuingChild (X q) q.val i j) := by
  intro w v X
  obtain ⟨hoccupied,ha,_⟩ := singleForkFinal_payingMeetLevels J g x y a hpay
  obtain ⟨_,_,⟨cover⟩⟩ := singleForkFinal_payingFourChildren J g x y a hpay strict
  obtain ⟨s,hs⟩ := cover.numbering a.property.2
  let Y := fun q => (X q).history.original
  let o₀ := singleForkChartRoles J 0
  let o₁ := singleForkChartRoles J 1
  have meet (q : SingleForkExterior) (hq : q ∈ singleForkScheduledClockCell J w v) :
      pairMeet (Y q) (o₀,o₁) = q.val :=
    singleForkFinal_originalMeet J w v hq
  have hrows : J.occupied.Nonempty := ⟨_,hoccupied⟩
  let slot (i : Fin J.secondCell.template.arity) :=
    if hi : continuesAtOriginalFork (X a) a.val i then s ⟨i,hi⟩ else 0
  refine ⟨slot,?_⟩
  intro q hq
  have act (i) : continuesAtOriginalFork (X q) q.val i ↔ continuesAtOriginalFork (X a) a.val i := by
    change q.val ≤ pairMeet (Y q) (i,o₀) ↔ a.val ≤ pairMeet (Y a) (i,o₀)
    rw [← meet q hq,← meet a ha]
    exact singleForkFinalMeet_comparison J g hrows w v hq ha o₀ o₁ i o₀
  refine ⟨act,?_⟩
  intro i j hi hj
  have hi' := (act i).mp hi
  have hj' := (act j).mp hj
  have hc : sameContinuingChild (X a) a.val i j ↔ sameContinuingChild (X q) q.val i j := by
    unfold sameContinuingChild
    change a.val < pairMeet (Y a) (i,j) ↔ q.val < pairMeet (Y q) (i,j)
    rw [lt_iff_not_ge,lt_iff_not_ge,← meet a ha,← meet q hq]
    exact not_congr (singleForkFinalMeet_comparison J g hrows w v ha hq i j o₀ o₁)
  dsimp only [slot]
  rw [dite_eq_left hi',dite_eq_left hj']
  exact (hs ⟨i,hi'⟩ ⟨j,hj'⟩).trans hc

theorem singleForkFinalTestedMeet_constant_of_noCross (g : AllGeometry choices)
    (nonempty : J.occupied.Nonempty) (w v : ℝ × ℝ) {q : SingleForkExterior}
    (hq : q ∈ singleForkScheduledClockCell J w v)
    (h : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
      pairMeet X.history.original X.first ≠ q.val ∧
      pairMeet X.history.original X.second ≠ q.val ∧
      ∀ i j, (i = X.first.1 ∨ i = X.first.2) → (j = X.second.1 ∨ j = X.second.2) →
        pairMeet X.history.original (i,j) ≠ q.val) :
    ∀ i j : Fin 4,
      let a := singleForkChartRoles J (Fin.natAdd 2 i)
      let b := singleForkChartRoles J (Fin.natAdd 2 j)
      let m := fun p => pairMeet (singleForkFinalSummand J
        (singleForkFinalFiberAt J w v p)).history.original (a,b)
      EqOn m (fun _ => m q) (singleForkScheduledClockCell J w v) := by
  let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let l (i : Fin 4) := singleForkChartRoles J (Fin.natAdd 2 i)
  have Xl (i : Fin 4) : testedTerminalLabels X i = l i := by fin_cases i <;> rfl
  obtain ⟨h₁,h₂,hCross⟩ := h
  have hFull (i j : Fin 4) : pairMeet X.history.original (l i,l j) ≠ q.val := by
    rw [← Xl,← Xl]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact (pairMeet_diag _ _).trans_ne q.property.2.ne'
      | exact h₁
      | exact h₂
      | exact (pairMeet_flip _ _ _).trans_ne h₁
      | exact (pairMeet_flip _ _ _).trans_ne h₂
      | exact hCross _ _ (Or.inl rfl) (Or.inl rfl)
      | exact hCross _ _ (Or.inl rfl) (Or.inr rfl)
      | exact hCross _ _ (Or.inr rfl) (Or.inl rfl)
      | exact hCross _ _ (Or.inr rfl) (Or.inr rfl)
      | exact (pairMeet_flip _ _ _).trans_ne (hCross _ _ (Or.inl rfl) (Or.inl rfl))
      | exact (pairMeet_flip _ _ _).trans_ne (hCross _ _ (Or.inl rfl) (Or.inr rfl))
      | exact (pairMeet_flip _ _ _).trans_ne (hCross _ _ (Or.inr rfl) (Or.inl rfl))
      | exact (pairMeet_flip _ _ _).trans_ne (hCross _ _ (Or.inr rfl) (Or.inr rfl))
  intro i j a b m t ht
  obtain hm | ⟨c,hc⟩ := singleForkFinalMeet_clock J w v g nonempty
    (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  · exact (hFull i j (hm hq)).elim
  · exact (hc ht).trans (hc hq).symm

theorem singleForkFinalPhysical_constant_of_noCross (g : AllGeometry choices)
    (nonempty : J.occupied.Nonempty) (w v : ℝ × ℝ) {q : SingleForkExterior}
    (hq : q ∈ singleForkScheduledClockCell J w v)
    (h : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
      pairMeet X.history.original X.first ≠ q.val ∧
      pairMeet X.history.original X.second ≠ q.val ∧
      ∀ i j, (i = X.first.1 ∨ i = X.first.2) → (j = X.second.1 ∨ j = X.second.2) →
        pairMeet X.history.original (i,j) ≠ q.val) :
    EqOn (singleForkFinalPhysicalReadout J w v)
      (fun _ => singleForkFinalPhysicalReadout J w v q) (singleForkScheduledClockCell J w v) := by
  intro b hb
  apply singleForkFinalPhysicalReadout_constant J w v
  intro i j
  exact singleForkFinalTestedMeet_constant_of_noCross J g nonempty w v hq h i j hb

private theorem choice_at_fixed_level_is_kept {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (c : AddressChoice H.vertices) (hc : legalChoice D H.skeleton c)
    {q : Level} (avoid : ∀ r ∈ choiceRanks c, freeQuantile D r ≠ q)
    {i : Fin (B.after.vertices+1)} (hi : B.after.skeleton.level i = q)
    (hLoc : Located B (choiceAddress D H.skeleton c) i) :
    ∃ j, B.keep.vertex j = i := by
  rcases c with j | ⟨j,r⟩
  · exact ⟨j,congrArg Prod.fst ((B.keep.keep_vertex j).symm.trans hLoc)⟩
  · have hLev := located_level B hc.2 hLoc
    exact (avoid r (by simp [choiceRanks]) (hLev.symm.trans hi)).elim

private theorem append_location_is_kept {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (cs : List (AddressChoice H.vertices))
    (extra : List (Fin (B.after.vertices+1)))
    (hOnly : OnlyAppendVertices B (cs.map (choiceAddress D H.skeleton)) extra) {q : Level}
    (choices : ∀ c ∈ cs, legalChoice D H.skeleton c ∧ ∀ r ∈ choiceRanks c, freeQuantile D r ≠ q)
    (hExtra : ∀ i ∈ extra, B.after.skeleton.level i ≠ q)
    {i : Fin (B.after.vertices+1)} (hi : B.after.skeleton.level i = q) :
    ∃ j, B.keep.vertex j = i := by
  rcases hOnly i with hold | ⟨p,hp,hLoc⟩ | hnew
  · exact hold
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact choice_at_fixed_level_is_kept B c (choices c hc).1 (choices c hc).2 hi hLoc
  · exact (hExtra i hnew hi).elim

private theorem terminal_extras_are_levelOne {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {q : Level} (hTop : q < 1) :
    ∀ i ∈ [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second],
      B.after.skeleton.level i ≠ q := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · rw [B.after.skeleton.ends]
    exact hTop.ne'
  · rw [B.after.skeleton.ends]
    exact hTop.ne'

theorem canonicalAppend_clock_vertex_kept {D : Trial} {k : ℕ} {H : HistoryTree k}
    (S : AddressedSource D H) (G : CanonicalAppendGeometry S)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u) {q : Level}
    (hTop : q < 1) (away : ∀ r ∈ u.creationRanks, freeQuantile D r ≠ q)
    (i : Fin ((u.apply S).after.vertices+1)) (hi : (u.apply S).after.skeleton.level i = q) :
    ∃ j, (u.apply S).keep.vertex j = i := by
  cases u with
  | oldPair a b hab =>
    exact append_location_is_kept (D := D) (S.oldPair a b hab) [] [] (G.1 a b hab).2.2.1
      (by simp) (by simp) hi
  | oldFresh j c =>
    obtain ⟨_,_,_,_,hOnly,_⟩ := G.2.1 j c hu
    let B := S.oldFresh j c
    refine append_location_is_kept B [c] [B.after.skeleton.terminal B.second] hOnly ?_ ?_ hi
    · intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact ⟨hu,away⟩
    · intro b hb
      rcases List.mem_singleton.mp hb with rfl
      rw [B.after.skeleton.ends]
      exact hTop.ne'
  | separate c d =>
    obtain ⟨_,_,_,_,_,_,_,hOnly,_⟩ := G.2.2.1 c d hu.1 hu.2
    let B := S.separate c d
    refine append_location_is_kept B [c,d]
      [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
      hOnly ?_ (terminal_extras_are_levelOne B hTop) hi
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hu.1,fun r hr => away r (List.mem_append_left _ hr)⟩
    · exact ⟨hu.2,fun r hr => away r (List.mem_append_right _ hr)⟩
  | same c =>
    obtain ⟨_,_,_,_,_,hOnly,_⟩ := G.2.2.2.1 c hu
    let B := S.same c
    refine append_location_is_kept B [c]
      [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
      hOnly ?_ (terminal_extras_are_levelOne B hTop) hi
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact ⟨hu,away⟩
  | branch c w =>
    obtain ⟨_,z,_,_,hz,_,_,_,_,_,hOnly,_⟩ := G.2.2.2.2.1 c w hu.1 hu.2.1 hu.2.2
    let B := S.branch c w
    refine append_location_is_kept B [c]
      [z,B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
      hOnly ?_ ?_ hi
    · intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact ⟨hu.1,fun r hr => away r (List.mem_append_left _ hr)⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact hz.trans_ne (away w (List.mem_append_right _ (by simp)))
      · exact terminal_extras_are_levelOne B hTop b h

theorem singleForkAppend_unique_clock_vertex {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hq : 0 < q) (hTop : q < 1)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (away : ∀ r ∈ u.creationRanks ++ v.creationRanks, freeQuantile D r ≠ q) :
    let X := A.val.summand u v
    let a := X.history.testedVertex (X.original 0,X.original 1)
    X.history.skeleton.level a = q ∧ ∀ i, X.history.skeleton.level i = q → i = a := by
  intro X a
  let H := A.val.base
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  obtain ⟨z,_,hl⟩ := forkMark_singleton A.property.2.1 A.property.2.2
  obtain ⟨_,_,_,_,coverage⟩ :=
    forkSkeleton_shape sameOriginalTerminal_of_contraction hq hTop H A.property.1 z hl
  have hBase (i : Fin (H.vertices+1)) (hi : H.skeleton.level i = q) : i = z := by
    rcases coverage i with rfl | rfl | ⟨j,rfl⟩
    · rw [H.skeleton.rootLevel] at hi
      exact (hq.ne hi).elim
    · rfl
    · rw [H.skeleton.ends] at hi
      exact (hTop.ne' hi).elim
  have hSeed : pairMeet H.original (0,1) = q := by
    obtain ⟨_,hOrig⟩ := A.property.1
    rw [hOrig]
    rfl
  have hMeet : pairMeet X.history.original (X.original 0,X.original 1) = q :=
    (keeps_pairMeet V (U.keep.spin 0) (U.keep.spin 1)).trans ((keeps_pairMeet U 0 1).trans hSeed)
  have ha : X.history.skeleton.level a = q :=
    (testedVertex_level X.history (X.original 0,X.original 1)).trans hMeet
  have one (i : Fin (V.after.vertices+1)) (hi : V.after.skeleton.level i = q) :
      i = V.keep.vertex (U.keep.vertex z) := by
    obtain ⟨j,rfl⟩ := canonicalAppend_clock_vertex_kept (A.val.second u) (A.val.secondGeometry u) v hv
      hTop (fun r hr => away r (List.mem_append_right _ hr)) i hi
    rw [keeps_level] at hi
    obtain ⟨k,rfl⟩ := canonicalAppend_clock_vertex_kept A.val.first A.val.firstGeometry u hu
      hTop (fun r hr => away r (List.mem_append_left _ hr)) j hi
    rw [keeps_level] at hi
    rw [hBase _ hi]
  exact ⟨ha,fun i hi => (one i hi).trans (one a ha).symm⟩

theorem splitContact_has_two_children {H : HistoryTree 2} (X : ConnectedSummand H)
    {q : Level} (hOrig : pairMeet X.history.original (X.original 0,X.original 1) = q)
    (unique : ∀ i, X.history.skeleton.level i = q →
      i = X.history.testedVertex (X.original 0,X.original 1))
    {i j : Fin X.arity} (hMeet : pairMeet X.history.original (i,j) = q) :
    continuesAtOriginalFork X q i ∧ continuesAtOriginalFork X q j ∧ ¬ sameContinuingChild X q i j := by
  have he : (commonPoint X.history i j).1 =
      X.history.testedVertex (X.original 0,X.original 1) :=
    unique _ ((testedVertex_level X.history (i,j)).trans hMeet)
  obtain ⟨hi,hj⟩ := commonPoint_ancestry X.history i j
  rw [he] at hi hj
  exact ⟨(continuesAtOriginalFork_iff_ancestry X hOrig i).2 hi,
    (continuesAtOriginalFork_iff_ancestry X hOrig j).2 hj,
    fun h => h.ne hMeet.symm⟩

private def uniqueOriginalVertex {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level) : Prop :=
  ∀ i, X.history.skeleton.level i = q →
    i = X.history.testedVertex (X.original 0,X.original 1)

private theorem uniqueOriginalVertex_of_heq {H : HistoryTree 2} {U U' : AddressedAppend H}
    {V : AddressedAppend U.after} {V' : AddressedAppend U'.after} (q : Level)
    (h₁ : U = U') (h₂ : HEq V V') :
    uniqueOriginalVertex (joinedAppend U V) q = uniqueOriginalVertex (joinedAppend U' V') q := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem singleForkFinal_unique_clock_vertex (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (q : SingleForkExterior)
    (occupies : shapePoint q J.shapeKey.1 J.shapeKey.2 (reservedRankAppendV4 _ _ (x,y)) ∈ J.occupied)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      q.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    ∀ i, X.history.skeleton.level i = q.val → i = X.history.testedVertex (X.original 0,X.original 1) := by
  intro w v X
  let t := reservedRankAppendV4 J.shapeKey.1.rankCount J.shapeKey.2.rankCount (x,y)
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 t
  have ez : z = ((q,w),v) := shapePoint_append _ _ _ _ _
  let p := J.lift ⟨z,occupies⟩
  have hp := J.lift_support ⟨z,occupies⟩
  let A := singleForkScheduledChoice choices g q
  let u := (J.row g).firstMove q z.1.2
  let v' := (J.row g).secondMove q z.1.2 z.2
  let Y := A.val.summand u v'
  have hc : u.coefficient D A.val.base.skeleton *
      v'.coefficient D (u.apply A.val.first).after.skeleton ≠ 0 := row_coefficient_ne J g z occupies
  have hu : legalMove D A.val.base.skeleton u := (legalMove_iff_reserved D A.val.base u).2
    (legal_of_moveWeight_ne A.val.base u (left_ne_zero_of_mul hc))
  have hv : legalMove D (u.apply A.val.first).after.skeleton v' := (legalMove_iff_reserved D _ v').2
    (legal_of_moveWeight_ne _ v' (right_ne_zero_of_mul hc))
  have roster := singleForkScheduledCreationRoster J g q t occupies
  change singleForkAppendCreationRoster A.val u v' = (singleForkRowRankNames J).zip (List.ofFn t) at roster
  have away : ∀ r ∈ u.creationRanks ++ v'.creationRanks, freeQuantile D r ≠ q.val := by
    intro r hr
    have hLists := singleForkAppendCreationRoster_ranks A.val u v'
    have hr' : r ∈ (singleForkAppendCreationRoster A.val u v').map Prod.snd :=
      (congrArg (fun l : List ℝ => r ∈ l) hLists).mpr hr
    rw [roster] at hr'
    obtain ⟨⟨name,r'⟩,hm,he⟩ := List.mem_map.mp hr'
    change r' = r at he
    obtain ⟨i,hi⟩ := (List.mem_ofFn' t r').mp (List.of_mem_zip hm).2
    intro hEq
    exact strict i (((congrArg (freeQuantile D) (hi.trans he)).trans hEq).symm)
  have hUnique : uniqueOriginalVertex Y q.val :=
    (singleForkAppend_unique_clock_vertex A u v' q.property.1 q.property.2 hu hv away).2
  have hFinal : singleForkFinalFiberAt J w v q = p := by
    have hz' : ((q,w),v) ∈ J.occupied := ez ▸ occupies
    exact (finalFiberAt_eq_lift J w v q hz').trans (congrArg J.lift (Subtype.ext ez.symm))
  have hEq : uniqueOriginalVertex Y q.val = uniqueOriginalVertex X q.val := by
    let read (s : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
      uniqueOriginalVertex ((singleForkScheduledChoice choices g s.1.1).val.summand
        ((J.row g).firstMove s.1.1 s.1.2)
        ((J.row g).secondMove s.1.1 s.1.2 s.2)) q.val
    change read z = uniqueOriginalVertex (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)) q.val
    rw [hFinal,← show J.flatten p = z from J.flatten_lift ⟨z,occupies⟩]
    exact uniqueOriginalVertex_of_heq q.val (J.row_firstAppend_flatten g p hp.1)
      (J.row_secondAppend_flatten g p hp.1 hp.2.1)
  change uniqueOriginalVertex X q.val
  rw [← hEq]
  exact hUnique

theorem singleForkFinal_payingPhysicalSplit (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let X := fun q => singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
    let cell := singleForkScheduledClockCell J w v
    EqOn (singleForkFinalPhysicalReadout J w v)
        (fun _ => singleForkFinalPhysicalReadout J w v a) cell ∨
      ∃ i j : Fin J.secondCell.template.arity,
        (i = (X a).first.1 ∨ i = (X a).first.2) ∧ (j = (X a).second.1 ∨ j = (X a).second.2) ∧
        ∀ q ∈ cell, continuesAtOriginalFork (X q) q.val i ∧
          continuesAtOriginalFork (X q) q.val j ∧ ¬ sameContinuingChild (X q) q.val i j := by
  intro w v X cell
  obtain ⟨hOcc,ha,_⟩ := singleForkFinal_payingMeetLevels J g x y a hpay
  obtain ⟨h₁,h₂,_⟩ := singleForkFinal_payingFourChildren J g x y a hpay strict
  by_cases hcross : ∃ i j : Fin J.secondCell.template.arity,
      (i = (X a).first.1 ∨ i = (X a).first.2) ∧ (j = (X a).second.1 ∨ j = (X a).second.2) ∧
        pairMeet (X a).history.original (i,j) = a.val
  · obtain ⟨i,j,hi,hj,hm⟩ := hcross
    have ho : shapePoint a J.shapeKey.1 J.shapeKey.2 (reservedRankAppendV4 _ _ (x,y)) ∈ J.occupied :=
      (shapePoint_append _ _ _ _ _).symm ▸ hOcc
    have hUnique := singleForkFinal_unique_clock_vertex J g x y a ho strict
    have ⟨hi₀,hj₀,hd⟩ := splitContact_has_two_children (X a) (singleForkFinal_originalMeet J w v ha) hUnique hm
    obtain ⟨s,hs⟩ := singleForkFinal_fourChildSlotsOn J g x y a hpay strict
    refine Or.inr ⟨i,j,hi,hj,fun q hq => ?_⟩
    have hiq := ((hs q hq).1 i).2 hi₀
    have hjq := ((hs q hq).1 j).2 hj₀
    refine ⟨hiq,hjq,fun he => hd ?_⟩
    exact ((hs a ha).2 i j hi₀ hj₀).1 (((hs q hq).2 i j hiq hjq).2 he)
  · apply Or.inl
    exact singleForkFinalPhysical_constant_of_noCross J g ⟨_,hOcc⟩ w v ha
      ⟨h₁,h₂,fun i j hi hj hm => hcross ⟨i,j,hi,hj,hm⟩⟩

theorem singleForkFinalFlatPayoff_eq_constantPhysical (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (h : EqOn (singleForkFinalPhysicalReadout J (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y))
      (fun _ => singleForkFinalPhysicalReadout J (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y) a)
      (singleForkScheduledClockCell J (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y))) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let c := singleForkFinalPhysicalReadout J w v a
    ∀ q ∈ singleForkScheduledClockCell J w v,
      let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
      singleForkScheduledFlatPayoff g J q.val (reservedRankAppendV4 _ _ (x,y)) =
        singleForkScheduledClockWeight g J w v q.val *
          (if singleForkDrawnV4 X then sourcePrefactor D false * scalarSourceCumulant D X 0 1 else 0) * c := by
  intro w v c q hq X
  have hv := singleForkScheduledFlatPayoff_eq_finalReadout g J x y q.val
  change singleForkScheduledFlatPayoff g J q.val (reservedRankAppendV4 _ _ (x,y)) =
    singleForkScheduledClockWeight g J w v q.val * singleForkFinalReadout J w v q.val at hv
  have hqi : q.val ∈ physicalInterior := q.property
  rw [hv,singleForkFinalReadout,dite_eq_left hqi]
  change singleForkScheduledClockWeight g J w v q.val *
    (if singleForkDrawnV4 X then sourcePrefactor D false * singleForkRawTestV4 (D := D) X else 0) = _
  have hp : physicalSourceMoment D X 0 1 (fun _ => 1) = c := h hq
  rw [singleForkRawTestV4,hp]
  split
  · ring
  · simp

theorem scalarProductMoment_variation_atMostFour {I S X : Type*} [LinearOrder I]
    [MeasurableSpace S] [MeasurableSpace X] {n : ℕ} (hn : n ≤ 4)
    (cell : Set I) (μ : I → Measure (S × X))
    (prob : ∀ q ∈ cell, IsProbabilityMeasure (μ q)) (side : S → ℝ) (hs : Measurable side)
    (bs : ∀ s, |side s| ≤ 1) (f : I → Fin n → X → ℝ)
    (hf : ∀ q ∈ cell, ∀ i, Measurable (f q i)) (bf : ∀ q ∈ cell, ∀ i x, |f q i x| ≤ 1)
    (transport : ∀ a ∈ cell, ∀ b ∈ cell, a ≤ b → ∃ κ : Kernel X X,
      IsMarkovKernel κ ∧ μ b = ((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ a ∧
        ∀ i x, f a i x = ∫ y, f b i y ∂κ x) :
    let value := fun q => ∫ x, side x.1 * ∏ i, f q i x.2 ∂μ q
    (∀ q ∈ cell, |value q| ≤ 1) ∧ eVariationOn value cell ≤ 6 := by
  intro value
  let padded (q : I) (i : Fin 4) (x : X) := if h : i.val < n then f q ⟨i.val,h⟩ x else 1
  let e := Fin.castLEEmb hn
  let active : Finset (Fin 4) := Finset.univ.map e
  have hvalue : (fun q => scalarProductMoment (μ q) side (padded q)) = value := by
    funext q
    unfold scalarProductMoment
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change side x.1 * productFour (fun i => padded q i x.2) =
      side x.1 * ∏ i, f q i x.2
    apply congrArg (fun t => side x.1 * t)
    rw [productFour,← Fin.prod_univ_four (fun i : Fin 4 => padded q i x.2)]
    calc
      _ = ∏ i ∈ active, padded q i x.2 := by
        symm
        apply Finset.prod_subset (Finset.subset_univ active)
        intro i _ hi
        have hne : ¬ i.val < n := by
          intro hi'
          apply hi
          exact Finset.mem_map.mpr ⟨⟨i.val,hi'⟩,Finset.mem_univ _,Fin.ext rfl⟩
        exact dite_eq_right hne
      _ = _ := by
        rw [Finset.prod_map]
        apply Finset.prod_congr rfl
        intro i _
        exact dite_eq_left i.isLt
  have hm (q : I) (hq : q ∈ cell) (i : Fin 4) : Measurable (padded q i) := by
    by_cases h : i.val < n
    · simpa only [padded,dite_eq_left h] using hf q hq ⟨i.val,h⟩
    · simp only [padded,dite_eq_right h,measurable_const]
  have hb (q : I) (hq : q ∈ cell) (i : Fin 4) (x : X) : |padded q i x| ≤ 1 := by
    by_cases h : i.val < n
    · simpa only [padded,dite_eq_left h] using bf q hq ⟨i.val,h⟩ x
    · simp only [padded,dite_eq_right h,abs_one,le_refl]
  have ht (a : I) (ha : a ∈ cell) (b : I) (hb' : b ∈ cell) (hab : a ≤ b) :
      ∃ κ : Kernel X X, IsMarkovKernel κ ∧
        μ b = ((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ a ∧
        ∀ i x, padded a i x = ∫ y, padded b i y ∂κ x := by
    obtain ⟨κ,hκ,hLaw,hMean⟩ := transport a ha b hb' hab
    refine ⟨κ,hκ,hLaw,?_⟩
    intro i x
    by_cases h : i.val < n
    · simpa only [padded,dite_eq_left h] using hMean ⟨i.val,h⟩ x
    · let := hκ
      simp only [padded,dite_eq_right h,integral_const,probReal_univ,one_smul]
  rw [← hvalue]
  exact scalarProductMoment_variation cell μ prob side hs bs padded hm hb ht

end SKUpper.Route
