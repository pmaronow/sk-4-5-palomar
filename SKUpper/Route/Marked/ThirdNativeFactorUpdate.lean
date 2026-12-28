module
public import SKUpper.Route.Marked.ThirdNativeFactorTests
public import SKUpper.Route.Marked.ThirdNativeTerminalPath
import all SKUpper.Route.Marked.ThirdNativeFactorTests
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private upd_prod from SKUpper.Route.Marked.ThirdNativeFactorTests

def FactorTests.initial (D : Trial) (p : Level) (color : Fin 3 → Fin 2) {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (tag : Option (EndPair k))
    (ht : ∀ e ∈ tag, pairMeet H.original e = p)
    (F : SourceTest D k) (R : ℝ) (hR : 0 ≤ R) (hF : ∀ σ, |F σ| ≤ R) : FactorTests D p color where
  raw := ⟨k,H,scalarSeed D tag,F⟩
  pos := hk
  tag := tag
  tagMeet := ht
  slots := fun _ => none
  distinct := by simp
  rate := R
  rate_nonneg := hR
  scalar := by intro σ; cases tag <;> simp [bitSlot,scalarSeed]
  rest := by intro σ; simpa only [restSlot,Option.elim_none,Finset.prod_const_one,mul_one] using hF σ

def FactorTests.independent (D : Trial) (p : Level) (color : Fin 3 → Fin 2) (H : HistoryTree 2)
    (i : Fin 3) : FactorTests D p color where
  raw := splitIndependentRawTest D H (color i) true
  pos := (by decide : 0 < 2)
  tag := none
  tagMeet := by simp
  slots := Function.update (fun _ => none) i (some ((0,1) : EndPair 2))
  distinct := by
    intro j e he
    by_cases h : j=i
    · subst j
      rw [Function.update_self] at he
      exact Option.some.inj he ▸ (show (0:Fin 2) ≠ 1 by decide)
    · simp [Function.update_of_ne h] at he
  rate := 1
  rate_nonneg := zero_le_one
  scalar := by
    intro σ
    dsimp only [splitIndependentRawTest,rawIndependentTest]
    rw [upd_prod (fun _ : Fin 3 => (none : Option (EndPair 2))) (fun j e => bitSlot D (color j) e σ)
      i (some (0,1)) rfl]
    simp [bitSlot,sourcePairTest]
  rest := by
    intro σ
    dsimp only [splitIndependentRawTest,rawIndependentTest]
    rw [upd_prod (fun _ : Fin 3 => (none : Option (EndPair 2))) (fun _ e => restSlot D H e σ)
      i (some (0,1)) rfl]
    simp [restSlot,pairMeet]

def factorTally {D p color} (xs : List (FactorTests D p color)) (i : Fin 3) :=
  xs.countP fun X => (X.slots i).isSome

def factorRate {D p color} (xs : List (FactorTests D p color)) : ℝ := (xs.map FactorTests.rate).prod

private theorem tally_zero {D p color} {xs : List (FactorTests D p color)} {i : Fin 3}
    (h : factorTally xs i = 0) {X} (hx : X ∈ xs) : X.slots i = none := by
  have hh := (List.countP_eq_zero.mp h) X hx
  cases he : X.slots i <;> simp_all

theorem factorTests_step {D : Trial} {p : Level} {color : Fin 3 → Fin 2} {i : Fin 3}
    {A : SourceChoices D} {xs ys : List (SplitRawTreeTest D)} {r : ℝ×ℝ} {w : ℝ}
    (step : TerminalStep A (color i) xs r w ys) (ds : List (FactorTests D p color))
    (old : ds.map FactorTests.raw = xs) (fresh : factorTally ds i = 0) :
    ∃ es : List (FactorTests D p color), es.map FactorTests.raw = ys ∧ factorRate es = factorRate ds ∧
      ∀ j, factorTally es j = factorTally ds j + (if j=i then 1 else 0) := by
  cases step with
  | within pre X post u hocc hpay =>
    obtain ⟨before,remainder,rfl,hpre,hr⟩ := List.map_eq_append_iff.mp old
    obtain ⟨Y,after,rfl,hY,hpost⟩ := List.map_eq_cons_iff.mp hr
    subst X
    have empty := tally_zero fresh (List.mem_append_right _ (show Y ∈ Y::after from List.mem_cons_self))
    let U := u.apply (A Y.raw.arity Y.raw.history)
    let Z := Y.insert U i empty
    refine ⟨before++Z::after,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,hpre,hpost]; rfl
    · simp only [factorRate,List.map_append,List.map_cons,List.prod_append,List.prod_cons]; rfl
    · intro j
      have hz : (Z.slots j).isSome = (if j=i then true else (Y.slots j).isSome) := by
        by_cases h : j=i
        · subst j; simp [Z,FactorTests.insert]
        · simp [Z,FactorTests.insert,h]
          cases Y.slots j <;> rfl
      simp only [factorTally,List.countP_append,List.countP_cons,hz]
      by_cases h : j=i
      · subst j; simp [empty,Nat.add_assoc]
      · simp [h]
  | independent pre X post s hs =>
    obtain ⟨before,remainder,rfl,hpre,hr⟩ := List.map_eq_append_iff.mp old
    obtain ⟨Y,after,rfl,hY,hpost⟩ := List.map_eq_cons_iff.mp hr
    subst X
    let Z := FactorTests.independent D p color ((A Y.raw.arity Y.raw.history).independent s) i
    refine ⟨before++Y::Z::after,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,hpre,hpost]; rfl
    · simp [factorRate,Z,FactorTests.independent,List.prod_append]
    · intro j
      have hz : (Z.slots j).isSome = decide (j=i) := by
        by_cases h : j=i <;> simp [Z,FactorTests.independent,Function.update,h] <;> rfl
      simp only [factorTally,List.countP_append,List.countP_cons,hz]
      by_cases h : j=i <;> simp [h] <;> omega

end SKUpper.Route.MarkedHeat.ThirdNative
