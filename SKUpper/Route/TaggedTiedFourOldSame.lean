module
public import SKUpper.Route.TaggedTiedFourConditional
public import SKUpper.Route.TaggedOldPairRoster
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked TaggedEarlierV3
open EarlierFirstLaterSubtree (kept_ancestry oldPair_keeps_laterSubtree)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem commonTaggedFork_oldPair {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S) {t : Fin (H.vertices+1)} {p : Level}
    (h : CommonTaggedFork H t p) (i j : Fin k) (hij : i ≠ j) :
    let U := S.oldPair i j hij
    CommonTaggedFork U.after (U.keep.vertex t) p := by
  intro U
  obtain ⟨h₁,h₂,_,_⟩ := hS.1 i j hij
  have lev := U.keep.same_time (t,H.skeleton.level t) (Or.inl rfl)
  rw [U.keep.keep_vertex] at lev
  refine ⟨lev.trans h.level,?_,?_⟩
  · intro a
    obtain ⟨a,rfl⟩ := oldPair_keepSpin_surjectiveV8 U h₁ h₂ a
    rw [← U.keep.terminals]
    exact (kept_ancestry U t _).mpr (h.descends a)
  · intro a b hne
    obtain ⟨a,rfl⟩ := oldPair_keepSpin_surjectiveV8 U h₁ h₂ a
    obtain ⟨b,rfl⟩ := oldPair_keepSpin_surjectiveV8 U h₁ h₂ b
    exact (keptPairMeet U a b).trans (h.meets a b (fun he => hne (congrArg U.keep.spin he)))

def tiedOldSameSummand {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (i j : Fin 4) (hij : i ≠ j) : ConnectedSummand A.val.base :=
  let u : A.val.FirstChoice := .oldPair i j hij
  let U := u.apply A.val.first
  let t := (A.val.base.contraction.point [.advance]).1
  A.val.summand u (.same (.inl (U.keep.vertex t)))

private def tiedOldSameKeep {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (i j : Fin 4) (hij : i ≠ j) : Fin 6 → Fin (tiedOldSameSummand A i j hij).arity :=
  let X := tiedOldSameSummand A i j hij
  let e : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  (Sum.elim X.original (fun l : Fin 2 => ![X.second.1,X.second.2] l)) ∘ e.symm

private theorem tiedOldSameKeep_injective {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (i j : Fin 4) (hij : i ≠ j) :
    Function.Injective (tiedOldSameKeep A i j hij) := by
  let u : A.val.FirstChoice := .oldPair i j hij
  let U := u.apply A.val.first
  let a : AddressChoice U.after.vertices := .inl (U.keep.vertex (A.val.base.contraction.point [.advance]).1)
  let V := (A.val.second u).same a
  obtain ⟨r,_,fresh₁,fresh₂,_,_,_⟩ := (A.val.secondGeometry u).2.2.2.1 a trivial
  have left (l : Fin 4) : ∀ r : Fin 2,
      V.keep.spin (U.keep.spin l) ≠ ![V.first,V.second] r := by
    intro r
    fin_cases r
    · exact fresh₁.1 (U.keep.spin l)
    · exact fresh₂.1 (U.keep.spin l)
  unfold tiedOldSameKeep
  apply Function.Injective.comp _ (Equiv.injective _)
  intro a b he
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl ((V.keep.spin_injective.comp U.keep.spin_injective) he)
  · exact (left a b he).elim
  · exact (left b a he.symm).elim
  · apply congrArg Sum.inr
    fin_cases a <;> fin_cases b
    · rfl
    · exact (V.distinct he).elim
    · exact (V.distinct he.symm).elim
    · rfl

def tiedOldSigns (i j : Fin 4) (s : Fin 4 → Configuration 1) : ℝ :=
  (Paper.spinSign (s 0 0) * Paper.spinSign (s 1 0)) *
    (Paper.spinSign (s i 0) * Paper.spinSign (s j 0))

private def freshSigns (s : Configuration 1 × Configuration 1) : ℝ :=
  Paper.spinSign (s.1 0) * Paper.spinSign (s.2 0)

private def oldSameSixRead (i j : Fin 4) (s : Fin 6 → Configuration 1) : ℝ :=
  tiedOldSigns i j (s ∘ Fin.castAdd 2) * freshSigns (s 4,s 5)

theorem tiedOldSame_scalarMoment_eq {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (hp : p < 1) (A : protectedAppendsChoice D p p) (i j : Fin 4) (hij : i ≠ j) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    scalarPairMoment D (tiedOldSameSummand A i j hij) 0 1 {0,1,2} =
      ∫ x, (∫ s : TaggedFourSpins, tiedOldSigns i j (fourOldSpinVector s)
        ∂((T x).prod (T x)).prod ((T x).prod (T x))) *
        (∫ s, Paper.spinSign (s 0) ∂T x)^2 ∂μ := by
  let t := (A.val.base.contraction.point [.advance]).1
  let u : A.val.FirstChoice := .oldPair i j hij
  let U := u.apply A.val.first
  let v : A.val.SecondChoice u := .same (.inl (U.keep.vertex t))
  let V := v.apply (A.val.second u)
  let X := tiedOldSameSummand A i j hij
  let G := X.history.original
  let e : Fin 6 ↪ Fin X.arity := ⟨tiedOldSameKeep A i j hij,tiedOldSameKeep_injective A i j hij⟩
  have hfirst : X.first = (X.original i,X.original j) := by
    exact Prod.ext (congrArg V.keep.spin (A.val.firstGeometry.1 i j hij).1)
      (congrArg V.keep.spin (A.val.firstGeometry.1 i j hij).2.1)
  have hcontacts : ∀ l r : Fin X.arity, l ≠ r → pairMeet G (l,r) = p :=
    (commonTaggedFork_same (A.val.secondGeometry u)
      (commonTaggedFork_oldPair A.val.firstGeometry (commonTaggedFork_protected A) i j hij) hp).meets
  have hLaw := tiedForkSix_conditionalLaw clock G e (fun i j h => hcontacts _ _ (fun he => h (e.injective he)))
    (oldSameSixRead i j)
  let R := responseScalarRow D
  let a := varianceMap D p
  let T := rowTerminalFromV3 R a
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  let f : TaggedFourSpins → ℝ := fun s => tiedOldSigns i j (fourOldSpinVector s)
  let pick (s : RawSample 1 G.tree) (l : Fin 6) := spinAt (G.labels (e l)) s.2
  have hpick : Measurable pick := Measurable.of_eval fun l =>
    (measurable_observationLeafSpin _ (G.labels (e l))).comp measurable_snd
  have hintegral : scalarPairMoment D X 0 1 {0,1,2} =
      ∫ s, oldSameSixRead i j s ∂tiedForkSelectedSpinLaw D G e := by
    change _ = ∫ s, oldSameSixRead i j s ∂(rawLaw R (varianceMap D ∘ G.level) G.tree).map pick
    rw [integral_map hpick.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    unfold scalarPairMoment
    apply integral_congr_ae
    exact .of_forall fun σ => by
      let g : Fin X.arity → Configuration 1 := fun l => spinAt (G.labels l) σ.2
      let enums : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
      have old (l : Fin 4) : pick σ (Fin.castAdd 2 l) = g (X.original l) := by
        change g (Sum.elim X.original (fun l : Fin 2 => ![X.second.1,X.second.2] l)
          (enums.symm (Fin.castAdd 2 l))) = _
        rw [← show enums (.inl l) = Fin.castAdd 2 l from rfl,Equiv.symm_apply_apply]
        rfl
      have h₄ : e 4 = X.second.1 := by
        change (Sum.elim X.original (fun l : Fin 2 => ![X.second.1,X.second.2] l))
          (enums.symm 4) = _
        rw [← show enums (.inr 0) = 4 from rfl,Equiv.symm_apply_apply]
        rfl
      have h₅ : e 5 = X.second.2 := by
        change (Sum.elim X.original (fun l : Fin 2 => ![X.second.1,X.second.2] l))
          (enums.symm 5) = _
        rw [← show enums (.inr 1) = 5 from rfl,Equiv.symm_apply_apply]
        rfl
      have fresh : freshSigns (pick σ 4,pick σ 5) = freshSigns (g X.second.1,g X.second.2) := by
        simp only [pick,g,h₄,h₅]
      simp only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
        Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),ConnectedSummand.pair,hfirst]
      simp only [oldSameSixRead,tiedOldSigns,Function.comp_apply,old]
      rw [fresh]
      simp only [g,G,freshSigns]
      ring
  rw [hintegral,hLaw]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hread (s : TiedForkSixSpins) : oldSameSixRead i j (tiedForkSixVector s) =
      f s.1 * freshSigns s.2 := by
    have he : tiedForkSixVector s ∘ Fin.castAdd 2 = fourOldSpinVector s.1 := by
      funext l
      fin_cases l <;> rfl
    unfold oldSameSixRead
    rw [he]
    rfl
  simp_rw [hread,integral_prod_mul]
  have one (x : RowEntrance 1) :
      (∫ s, freshSigns s ∂(T x).prod (T x)) = (∫ s, Paper.spinSign (s 0) ∂T x)^2 := by
    let F := fun s : Configuration 1 => Paper.spinSign (s 0)
    change (∫ s : Configuration 1 × Configuration 1, F s.1 * F s.2 ∂(T x).prod (T x)) = _
    rw [integral_prod_mul F F,pow_two]
  rw [one]

end SKUpper.Route
