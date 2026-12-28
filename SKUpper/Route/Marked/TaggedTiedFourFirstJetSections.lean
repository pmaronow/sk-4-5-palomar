module
public import SKUpper.Route.TaggedTiedFourFirstJetPrice
public import SKUpper.Route.Marked.TaggedTiedFourEntranceFubini
public import SKUpper.Route.Marked.TaggedTiedFourJetBounds
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route

open TaggedEarlierV3 TaggedLaterV3
open EarlierFirstLaterRankLaw (laterRanks)
open private measurableSet_laterRanks from SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem measurable_childCoefficients {Z : Type} [MeasurableSpace Z]
    (xs : List (Z → ℝ × ℝ)) (h : ∀ f ∈ xs, Measurable f) :
    Measurable (fun z => childProductCoefficients (xs.map fun f => f z)) := by
  induction xs with
  | nil => exact measurable_const
  | cons f tail ih =>
    have hf := h f List.mem_cons_self
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact (hf.fst.mul ht.fst).prodMk
      (((hf.snd.mul ht.fst).add (hf.fst.mul ht.snd.fst)).prodMk
        (((measurable_const.mul hf.snd).mul ht.snd.fst).add (hf.fst.mul ht.snd.snd)))

private theorem childCoefficients_bound {B : ℝ} (hB : 1 ≤ B)
    (xs : List (ℝ × ℝ)) (h : ∀ j ∈ xs, ‖j.1‖ ≤ B ∧ ‖j.2‖ ≤ B) :
    let c := childProductCoefficients xs
    let L := (3 * B) ^ xs.length
    ‖c.1‖ ≤ L ∧ ‖c.2.1‖ ≤ L ∧ ‖c.2.2‖ ≤ L := by
  induction xs with
  | nil => norm_num [childProductCoefficients]
  | cons a as ih =>
    obtain ⟨ha,hda⟩ := h a List.mem_cons_self
    obtain ⟨hb,hdb,hcross⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    let c := childProductCoefficients as
    let L := (3 * B) ^ as.length
    change ‖a.1 * c.1‖ ≤ (3 * B) ^ (as.length + 1) ∧
      ‖a.2 * c.1 + a.1 * c.2.1‖ ≤ (3 * B) ^ (as.length + 1) ∧
      ‖2 * a.2 * c.2.1 + a.1 * c.2.2‖ ≤ (3 * B) ^ (as.length + 1)
    have hBn : 0 ≤ B := zero_le_one.trans hB
    have hL : 0 ≤ L := by unfold L; positivity
    have mulBound {s t : ℝ} (hs : ‖s‖ ≤ B) (ht : ‖t‖ ≤ L) : ‖s * t‖ ≤ B * L := by
      rw [norm_mul]
      exact mul_le_mul hs ht (norm_nonneg _) hBn
    rw [pow_succ']
    have e₁ := mulBound ha hb
    have e₂ := (norm_add_le _ _).trans (add_le_add (mulBound hda hb) (mulBound ha hdb))
    have e₃ : ‖2 * a.2 * c.2.1 + a.1 * c.2.2‖ ≤ 2 * (B * L) + B * L := by
      apply (norm_add_le _ _).trans
      rw [mul_assoc (2 : ℝ),norm_mul,show ‖(2 : ℝ)‖ = 2 by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left (mulBound hda hdb) (by norm_num)) (mulBound ha hcross)
    change ‖a.1 * c.1‖ ≤ 3 * B * L ∧ ‖a.2 * c.1 + a.1 * c.2.1‖ ≤ 3 * B * L ∧
      ‖2 * a.2 * c.2.1 + a.1 * c.2.2‖ ≤ 3 * B * L
    exact ⟨e₁.trans (by nlinarith), e₂.trans (by nlinarith), e₃.trans (by ring_nf; rfl)⟩

private local instance sumMeasurableSingleton {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] :
    MeasurableSingletonClass (U ⊕ V) where
  measurableSet_singleton z := by
    rcases z with u | v <;> rw [measurableSet_sum_iff]
    · constructor
      · convert measurableSet_singleton u using 1
        ext x
        simp
      · convert (MeasurableSet.empty : MeasurableSet (∅ : Set V)) using 1
        ext x
        simp
    · constructor
      · convert (MeasurableSet.empty : MeasurableSet (∅ : Set U)) using 1
        ext x
        simp
      · convert measurableSet_singleton v using 1
        ext x
        simp

private abbrev EndpointTag := Fin 4 ⊕ (Fin 4 ⊕ Fin 1)
private abbrev EndpointCode := EndpointTag ⊕ Fin 1

private def endpointAt : EndpointTag → ℝ → TiedFourFirstEndpoint
  | .inl i, _ => .old i
  | .inr (.inl i), w => .rank i w
  | .inr (.inr _), _ => .vertex

private def endpointRead : EndpointCode → ℝ → Option TiedFourFirstEndpoint
  | .inl c, w => some (endpointAt c w)
  | .inr _, _ => none

private def freshCode {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (b : AddressChoice A.val.base.vertices) : EndpointCode :=
  let T := A.val.base.skeleton
  let t := (A.val.base.contraction.point [.advance]).1
  if choiceAddress D T b = (t,p) then .inl (.inr (.inr 0))
  else Sum.elim (fun _ => .inr 0) (fun z =>
    if h : ∃ j : Fin 4, T.terminal j = z.1 then .inl (.inr (.inl (Classical.choose h)))
    else .inr 0) b

private def freshRank {v : ℕ} : AddressChoice v → ℝ := Sum.elim (fun _ => 0) Prod.snd

private theorem freshCode_measurable {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    Measurable (freshCode A) := by
  apply Measurable.ite (measurableSet_eq_fun (measurable_choiceAddress D A.val.base.skeleton) measurable_const)
    measurable_const
  let code (i : Fin (A.val.base.vertices+1)) : EndpointCode :=
    if h : ∃ j : Fin 4, A.val.base.skeleton.terminal j = i then .inl (.inr (.inl (Classical.choose h)))
    else .inr 0
  exact measurable_fun_sum measurable_const ((measurable_of_finite code).comp measurable_fst)

private theorem freshRank_measurable (v : ℕ) : Measurable (freshRank (v := v)) :=
  measurable_fun_sum measurable_const measurable_snd

private theorem freshEndpoint_eq_code {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (b : AddressChoice A.val.base.vertices) :
    tiedFourFirstFreshEndpoint A b = endpointRead (freshCode A b) (freshRank b) := by
  by_cases h : choiceAddress D A.val.base.skeleton b = ((A.val.base.contraction.point [.advance]).1,p)
  · simp only [tiedFourFirstFreshEndpoint, freshCode, h, ite_true, endpointRead, endpointAt]
  · cases b with
    | inl i => simp only [tiedFourFirstFreshEndpoint, freshCode, h, ite_false,Sum.elim_inl, endpointRead]
    | inr z =>
      simp only [tiedFourFirstFreshEndpoint, freshCode, h, ite_false, Sum.elim_inr, freshRank]
      split <;> rfl

private def fourEndpointJets (D : Trial) (p : Level)
    (E : Option (TiedFourFirstEndpoint × TiedFourFirstEndpoint)) (x : ℝ) : List (ℝ × ℝ) :=
  let a := varianceMap D p
  let raw := childJetAt (scalarColumnGradient D a) x
  match E with
  | none => []
  | some (e,f) =>
    let arm (i : Fin 4) :=
      let original : ℕ := if i = 0 ∨ i = 1 then 1 else 0
      let n := original + e.oldAt i + f.oldAt i
      match (e.rankAt i).or (f.rankAt i) with
      | none => if n % 2 = 1 then raw else (1,0)
      | some w =>
        if n % 2 = 1 then
          childJetAt (tiedFourPairContinuation D a (varianceMap D (freeQuantile D w))) x
        else raw
    List.ofFn arm ++ e.vertexJets raw ++ f.vertexJets raw

private def codeEndpoints (s t : EndpointCode) (v w : ℝ) :
    Option (TiedFourFirstEndpoint × TiedFourFirstEndpoint) :=
  (endpointRead s v).bind fun e => (endpointRead t w).map fun f => (e,f)

private theorem measurable_fixedEndpointJets {Z : Type} [MeasurableSpace Z] {D : Trial}
    (geometry : VarianceClockGeometry D) (p : Level) (s t : EndpointCode)
    {v w x : Z → ℝ} (hv : Measurable v) (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun z => childPairCoefficient (fourEndpointJets D p (codeEndpoints s t (v z) (w z)) (x z))) := by
  let a := varianceMap D p
  let raw := childJetAt (scalarColumnGradient D a) ∘ x
  have hr : Measurable raw := (tiedFourGradientJet_measurable D a).comp hx
  have mono := geometry.2.2.2.2.1.monotone
  have hq : Measurable (fun w => varianceMap D (freeQuantile D w)) :=
    mono.measurable.comp (parisiFreeQuantile_measurable D.profile.val D.s)
  have pair {u : Z → ℝ} (hu : Measurable u) : Measurable (fun z =>
      childJetAt (tiedFourPairContinuation D a (varianceMap D (freeQuantile D (u z)))) (x z)) :=
    (tiedFourPairJet_measurable D geometry.2.2.1 a).comp ((hq.comp hu).prodMk hx)
  cases s with
  | inr _ => exact measurable_const
  | inl s =>
    cases t with
    | inr _ => exact measurable_const
    | inl t =>
      let e z := endpointAt s (v z)
      let f z := endpointAt t (w z)
      let arm (i : Fin 4) (z : Z) :=
        let original : ℕ := if i = 0 ∨ i = 1 then 1 else 0
        let n := original + (e z).oldAt i + (f z).oldAt i
        match ((e z).rankAt i).or ((f z).rankAt i) with
        | none => if n % 2 = 1 then raw z else (1,0)
        | some u => if n % 2 = 1 then
            childJetAt (tiedFourPairContinuation D a (varianceMap D (freeQuantile D u))) (x z)
          else raw z
      have mArm (i : Fin 4) : Measurable (arm i) := by
        rcases s with l | (l | _) <;> rcases t with j | (j | _) <;>
          simp only [arm,e,f,endpointAt,TiedFourFirstEndpoint.oldAt,TiedFourFirstEndpoint.rankAt]
        all_goals
          split_ifs <;> simp only [Option.none_or, Option.some_or] <;>
            first | exact hr | exact measurable_const | exact pair hv | exact pair hw
      let vertex (c : EndpointTag) : List (Z → ℝ × ℝ) := match c with
        | .inr (.inr _) => [raw]
        | _ => []
      have vertexEval (c : EndpointTag) (u : ℝ) (z : Z) :
          (vertex c).map (fun g => g z) = (endpointAt c u).vertexJets (raw z) := by
        rcases c with l | (l | _) <;> rfl
      have mVertex (c : EndpointTag) (g : Z → ℝ × ℝ) (hg : g ∈ vertex c) : Measurable g := by
        rcases c with l | (l | _) <;> simp only [vertex,List.not_mem_nil,List.mem_singleton] at hg
        exact hg ▸ hr
      let L := List.ofFn arm ++ vertex s ++ vertex t
      have mL (g : Z → ℝ × ℝ) (hg : g ∈ L) : Measurable g := by
        simp only [L,List.mem_append,List.mem_ofFn] at hg
        rcases hg with (⟨i,rfl⟩ | hs) | ht
        · exact mArm i
        · exact mVertex s g hs
        · exact mVertex t g ht
      have hm := (measurable_childCoefficients L mL).snd.snd
      have list_eq (z : Z) :
          L.map (fun g => g z) = fourEndpointJets D p (codeEndpoints (.inl s) (.inl t) (v z) (w z)) (x z) := by
        change (List.ofFn arm ++ vertex s ++ vertex t).map (fun g => g z) =
          List.ofFn (fun i => arm i z) ++ (endpointAt s (v z)).vertexJets (raw z) ++
            (endpointAt t (w z)).vertexJets (raw z)
        rw [List.map_append, List.map_append, vertexEval, vertexEval, List.map_ofFn]
        rfl
      simpa only [childPairCoefficient, list_eq] using hm

private theorem measurable_finiteCase {Z I : Type} [MeasurableSpace Z]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {s : Z → I} (hs : Measurable s) (f : I → Z → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun z => f (s z) z) := by
  let H (i : I) := {z | s z = i}
  have eq : (fun z => f (s z) z) = fun z => ∑ i, (H i).indicator (f i) z := by
    funext z
    rw [Finset.sum_eq_single (s z)]
    · exact (indicator_of_mem (show z ∈ H (s z) from rfl) _).symm
    · intro i _ h
      exact indicator_of_notMem (show z ∉ H i from fun e => h e.symm) _
    · simp
  rw [eq]
  exact Finset.measurable_sum _ fun i _ => (hf i).indicator (hs (measurableSet_singleton i))

private theorem measurable_codeJets {Z : Type} [MeasurableSpace Z] {D : Trial}
    (geometry : VarianceClockGeometry D) (p : Level) {s t : Z → EndpointCode}
    (hs : Measurable s) (ht : Measurable t) {v w x : Z → ℝ}
    (hv : Measurable v) (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun z => childPairCoefficient (fourEndpointJets D p
      (codeEndpoints (s z) (t z) (v z) (w z)) (x z))) :=
  measurable_finiteCase hs _ fun e => measurable_finiteCase ht _ fun f =>
    measurable_fixedEndpointJets geometry p e f hv hw hx

private theorem jets_universalBound {D : Trial} (geometry : VarianceClockGeometry D)
    (p : Level) :
    let B := 1 + 2 * Real.exp (Real.sqrt (scalarSpeed D) ^ 2)
    ∀ E x, ‖childPairCoefficient (fourEndpointJets D p E x)‖ ≤ (3 * B) ^ 6 := by
  intro B E x
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.exp_pos (Real.sqrt (scalarSpeed D) ^ 2)]
  have hl : (fourEndpointJets D p E x).length ≤ 6 := by
    cases E with
    | none => simp [fourEndpointJets]
    | some z =>
      obtain ⟨e,f⟩ := z
      cases e <;> cases f <;> simp [fourEndpointJets,TiedFourFirstEndpoint.vertexJets]
  let a := varianceMap D p
  let raw := childJetAt (scalarColumnGradient D a) x
  have hr : ‖raw.1‖ ≤ B ∧ ‖raw.2‖ ≤ B :=
    ⟨(tiedFourGradientJet_bound D a x).1.trans hB, (tiedFourGradientJet_bound D a x).2.trans hB⟩
  have hn : ‖(1 : ℝ)‖ ≤ B ∧ ‖(0 : ℝ)‖ ≤ B := ⟨by simpa using hB,by simpa using zero_le_one.trans hB⟩
  have hpair (w : ℝ) :
      let j := childJetAt (tiedFourPairContinuation D a (varianceMap D (freeQuantile D w))) x
      ‖j.1‖ ≤ B ∧ ‖j.2‖ ≤ B := by
    obtain ⟨h₁,h₂⟩ := tiedFourPairJet_bound D geometry.2.2.1 a (varianceMap D (freeQuantile D w)) x
    exact ⟨h₁.trans hB,h₂.trans (by dsimp [B]; linarith)⟩
  have hj (j : ℝ × ℝ) (hj : j ∈ fourEndpointJets D p E x) : ‖j.1‖ ≤ B ∧ ‖j.2‖ ≤ B := by
    cases E with
    | none => exact (List.not_mem_nil hj).elim
    | some z =>
      obtain ⟨e,f⟩ := z
      simp only [fourEndpointJets,List.mem_append,List.mem_ofFn] at hj
      rcases hj with (⟨i,rfl⟩ | he) | hf
      · split <;> split_ifs <;> first | exact hr | exact hn | exact hpair _
      · cases e <;> simp only [TiedFourFirstEndpoint.vertexJets,List.not_mem_nil,List.mem_singleton] at he
        exact he ▸ hr
      · cases f <;> simp only [TiedFourFirstEndpoint.vertexJets,List.not_mem_nil,List.mem_singleton] at hf
        exact hf ▸ hr
  exact (childCoefficients_bound hB _ hj).2.2.trans (pow_le_pow_right₀ (by linarith) hl)

private theorem firstJets_eq_endpoints {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) (x : ℝ) :
    tiedFourFirstChildJets A u x = fourEndpointJets D p (tiedFourFirstEndpoints A u) x := rfl

private def maskedTiedFourFirstJet {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) (x : ℝ) : ℝ :=
  if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x) else 0

private theorem maskedFirstJet_bound {D : Trial} (geometry : VarianceClockGeometry D)
    {p : Level} (A : protectedAppendsChoice D p p) :
    let B := 1 + 2 * Real.exp (Real.sqrt (scalarSpeed D) ^ 2)
    ∀ u x, ‖maskedTiedFourFirstJet A u x‖ ≤ (3 * B) ^ 6 := by
  intro B u x
  by_cases h : taggedTiedFirstBeforeGate A u
  · rw [maskedTiedFourFirstJet, ite_eq_left h, firstJets_eq_endpoints]
    exact jets_universalBound geometry p _ x
  · rw [maskedTiedFourFirstJet, ite_eq_right h, norm_zero]
    dsimp [B]
    positivity

private theorem firstJet_old_measurable {D : Trial} (geometry : VarianceClockGeometry D)
    {p : Level} (A : protectedAppendsChoice D p p) (i j : Fin 4) (h : i ≠ j) :
    Measurable (maskedTiedFourFirstJet A (.oldPair i j h)) := by
  change Measurable (fun x => maskedTiedFourFirstJet A (.oldPair i j h) x)
  simpa only [maskedTiedFourFirstJet, taggedTiedFirstBeforeGate, ite_true, firstJets_eq_endpoints,
    tiedFourFirstEndpoints, codeEndpoints, endpointRead, endpointAt, Option.bind, Option.map, id_eq] using
    (measurable_fixedEndpointJets (Z := ℝ) geometry p (.inl (.inl i)) (.inl (.inl j))
      (v := fun _ => 0) (w := fun _ => 0) measurable_const measurable_const measurable_id)

private theorem firstJet_fresh_measurable {D : Trial} (geometry : VarianceClockGeometry D)
    {p : Level} (A : protectedAppendsChoice D p p) (i : Fin 4) :
    Measurable (fun z : ℝ × AddressChoice A.val.base.vertices =>
      maskedTiedFourFirstJet A (.oldFresh i z.2) z.1) := by
  let Z := ℝ × AddressChoice A.val.base.vertices
  let T := A.val.base.skeleton
  have ma : Measurable (fun z : Z => choiceAddress D T z.2) :=
    (measurable_choiceAddress D T).comp measurable_snd
  have meet := Marked.FiveScore.measurable_addressMeetV4 T
  have gate : MeasurableSet {z : Z | taggedTiedFirstBeforeGate A (.oldFresh i z.2)} :=
    measurableSet_eq_fun (meet.comp (measurable_const.prodMk ma)) measurable_const
  apply Measurable.ite gate _ measurable_const
  have hm := measurable_codeJets geometry p
    (s := fun _ : Z => .inl (.inl i)) (t := fun z => freshCode A z.2)
    measurable_const ((freshCode_measurable A).comp measurable_snd)
    (v := fun _ => 0) (w := fun z => freshRank z.2)
    measurable_const ((freshRank_measurable _).comp measurable_snd) measurable_fst
  simpa only [firstJets_eq_endpoints,tiedFourFirstEndpoints, freshEndpoint_eq_code, codeEndpoints,
    endpointRead, endpointAt, Option.bind] using hm

private theorem firstJet_separate_measurable {D : Trial} (geometry : VarianceClockGeometry D)
    {p : Level} (A : protectedAppendsChoice D p p) :
    Measurable (fun z : ℝ × (AddressChoice A.val.base.vertices × AddressChoice A.val.base.vertices) =>
      maskedTiedFourFirstJet A (.separate z.2.1 z.2.2) z.1) := by
  let Z := ℝ × (AddressChoice A.val.base.vertices × AddressChoice A.val.base.vertices)
  let T := A.val.base.skeleton
  let t := (A.val.base.contraction.point [.advance]).1
  have m₁ : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have m₂ : Measurable (fun z : Z => z.2.2) := measurable_snd.comp measurable_snd
  have ma := measurable_choiceAddress D T
  have meet := Marked.FiveScore.measurable_addressMeetV4 T
  have later := measurableSet_laterRanks D T (by decide) t
  have gate : MeasurableSet {z : Z | taggedTiedFirstBeforeGate A (.separate z.2.1 z.2.2)} :=
    (measurableSet_eq_fun (meet.comp ((ma.comp m₁).prodMk (ma.comp m₂))) measurable_const).inter
      ((m₁ later).inter (m₂ later))
  apply Measurable.ite gate _ measurable_const
  have hm := measurable_codeJets geometry p ((freshCode_measurable A).comp m₁)
    ((freshCode_measurable A).comp m₂) ((freshRank_measurable _).comp m₁)
    ((freshRank_measurable _).comp m₂) (measurable_fst : Measurable (Prod.fst : Z → ℝ))
  simpa only [firstJets_eq_endpoints,tiedFourFirstEndpoints,freshEndpoint_eq_code,codeEndpoints,Function.comp_apply] using hm

private theorem firstJet_same_measurable {D : Trial} (geometry : VarianceClockGeometry D)
    {p : Level} (A : protectedAppendsChoice D p p) :
    Measurable (fun z : ℝ × AddressChoice A.val.base.vertices =>
      maskedTiedFourFirstJet A (.same z.2) z.1) := by
  let Z := ℝ × AddressChoice A.val.base.vertices
  let T := A.val.base.skeleton
  have ma : Measurable (fun z : Z => choiceAddress D T z.2) :=
    (measurable_choiceAddress D T).comp measurable_snd
  have gate : MeasurableSet {z : Z | taggedTiedFirstBeforeGate A (.same z.2)} :=
    measurableSet_eq_fun ma measurable_const
  apply Measurable.ite gate _ measurable_const
  have code : Measurable (fun z : Z => freshCode A z.2) := (freshCode_measurable A).comp measurable_snd
  have rank : Measurable (fun z : Z => freshRank z.2) := (freshRank_measurable _).comp measurable_snd
  have hm := measurable_codeJets geometry p code code rank rank
    (measurable_fst : Measurable (Prod.fst : Z → ℝ))
  convert hm using 1
  funext z
  simp only [firstJets_eq_endpoints, tiedFourFirstEndpoints, freshEndpoint_eq_code, codeEndpoints]
  cases endpointRead (freshCode A z.2) (freshRank z.2) <;> rfl

theorem tiedFourFirstChildJets_entranceFubini {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (geometry : VarianceClockGeometry D) :
    oldAndCurrentIntegral (D := D) A.val.base (fun u =>
      if taggedTiedFirstBeforeGate A u then
        scalarColumnTransition D 0 (varianceMap D p)
          (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0
      else 0) =
    scalarColumnTransition D 0 (varianceMap D p) (fun x =>
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x)
        else 0)) 0 := by
  have h := oldAndCurrentIntegral_scalarEntranceFubini A.val.base (varianceMap D p) geometry.2.2.1
    (F := maskedTiedFourFirstJet A) (maskedFirstJet_bound geometry A)
    (firstJet_old_measurable geometry A) (firstJet_fresh_measurable geometry A)
    (firstJet_separate_measurable geometry A) (firstJet_same_measurable geometry A)
  have eq (u : A.val.FirstChoice) :
      scalarColumnTransition D 0 (varianceMap D p) (maskedTiedFourFirstJet A u) 0 =
        if taggedTiedFirstBeforeGate A u then
          scalarColumnTransition D 0 (varianceMap D p)
            (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0 else 0 := by
    by_cases gate : taggedTiedFirstBeforeGate A u
    · rw [ite_eq_left gate]
      congr 1
      funext x
      exact ite_eq_left gate
    · rw [ite_eq_right gate,show maskedTiedFourFirstJet A u = (fun _ => 0) from funext
        (fun _ => ite_eq_right gate)]
      change scalarColumnTransition D (↑(0 : Level)) (varianceMap D p) (fun _ => 0) 0 = 0
      rw [scalarColumnTransition_eq_pinned D (0 : Level) (varianceMap D p) (varianceMap D p).property.1]
      simp only [scalarTransitionExpectation, integral_zero]
  simp_rw [eq] at h
  exact h

theorem tiedFourFirstChildJets_entrancePrice {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (geometry : VarianceClockGeometry D)
    (pointwise : ∀ x, oldAndCurrentIntegral (D := D) A.val.base (fun u =>
      if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x) else 0) =
      fourChildTrace D p x) :
    oldAndCurrentIntegral (D := D) A.val.base (fun u =>
      if taggedTiedFirstBeforeGate A u then
        scalarColumnTransition D 0 (varianceMap D p)
          (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0
      else 0) =
      scalarColumnTransition D 0 (varianceMap D p) (fourChildTrace D p) 0 := by
  rw [tiedFourFirstChildJets_entranceFubini A geometry]
  exact congrArg (fun f => scalarColumnTransition D 0 (varianceMap D p) f 0) (funext pointwise)

theorem tiedFourFirstRankJetPrice_of_pointwise
    (pointwise : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
      SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
        ∀ (A : protectedAppendsChoice D p p) (x : ℝ),
          oldAndCurrentIntegral (D := D) A.val.base (fun u =>
            if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x)
            else 0) = fourChildTrace D p x) :
    TiedFourFirstRankJetPriceStatement := by
  intro D K tag htag hD p hp A
  have clock := Marked.trialVarianceTransportV4 D K tag hD
  have geometry : VarianceClockGeometry D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact clock.1
    | middle => exact clock.1
  exact tiedFourFirstChildJets_entrancePrice A geometry (pointwise D K tag htag hD p hp A)

end SKUpper.Route
