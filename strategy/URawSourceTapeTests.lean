module
public import URawSourceTape
public import UActualComparison
import all SKUpper.Route.BothFreshFingerprint
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
  SKUpper SKUpper.Marked SKUpper.Route FiniteTerminalGenealogy
open scoped BigOperators Classical

namespace SKSharp.RawTape
noncomputable section

open MarkedHeat.ThirdNative
open private pairMeet_keep from SKUpper.Route.BothFreshFingerprint

set_option backward.isDefEq.respectTransparency false

def pairDefect {D : Trial} (X : RawTreeTest D) (ab : Fin X.arity × Fin X.arity)
    (σ : Fin X.arity → SourceSpin D) : ℝ :=
  sourceDefect D (pairMeet X.history.original ab) (σ ab.1) (σ ab.2)

structure DecoratedTest (D : Trial) where
  raw : RawTreeTest D
  arity_pos : 0 < raw.arity
  coefficient : ℝ
  coefficient_nonneg : 0 ≤ coefficient
  pairs : List (Fin raw.arity × Fin raw.arity)
  distinct : ∀ ab ∈ pairs, ab.1 ≠ ab.2
  bound : ∀ σ, |raw.test σ| ≤ coefficient * (pairs.map (fun ab => |pairDefect raw ab σ|)).prod

private theorem abs_sourceProbeFeature (D : Trial) (c : Fin 2) (σ : SourceSpin D) :
    |sourceProbeFeature D c σ| = 1 := by
  unfold sourceProbeFeature
  cases σ (probeSite D c) <;> norm_num [Paper.spinSign]

private theorem sourcePairTest_abs (D : Trial) (c : Fin 2) (z : Level) (σ τ : SourceSpin D) :
    |sourcePairTest D c (sourceDefect D) z σ τ| = |sourceDefect D z σ τ| := by
  simp only [sourcePairTest, abs_mul, abs_sourceProbeFeature, one_mul]

def DecoratedTest.insert {D : Trial} (X : DecoratedTest D)
    (B : AddressedAppend X.raw.history) (c : Fin 2) : DecoratedTest D where
  raw := X.raw.insert B (sourcePairTest D c (sourceDefect D))
  arity_pos := Nat.zero_lt_of_lt B.first.isLt
  coefficient := X.coefficient
  coefficient_nonneg := X.coefficient_nonneg
  pairs := (B.first,B.second) :: X.pairs.map fun ab => (B.keep.spin ab.1, B.keep.spin ab.2)
  distinct := by
    intro ab h
    rcases List.mem_cons.mp h with rfl | h
    · exact B.distinct
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact fun he => X.distinct a ha (B.keep.spin_injective he)
  bound := by
    intro σ
    change (Fin B.arity → SourceSpin D) at σ
    let P (ab : Fin B.arity × Fin B.arity) :=
      |sourceDefect D (pairMeet B.after.original ab) (σ ab.1) (σ ab.2)|
    let z := pairMeet B.after.original (B.first,B.second)
    have he (ab : Fin X.raw.arity × Fin X.raw.arity) :
        P (B.keep.spin ab.1, B.keep.spin ab.2) =
          |pairDefect X.raw ab (σ ∘ B.keep.spin)| := by
      rcases ab with ⟨i,j⟩
      dsimp only [P]
      rw [pairMeet_keep B i j]
      rfl
    change |X.raw.test (σ ∘ B.keep.spin) *
        sourcePairTest D c (sourceDefect D) z (σ B.first) (σ B.second)| ≤
      X.coefficient * (((B.first,B.second) :: X.pairs.map (fun ab =>
        (B.keep.spin ab.1, B.keep.spin ab.2))).map P).prod
    simp only [abs_mul, sourcePairTest_abs, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, he]
    let r := |sourceDefect D z (σ B.first) (σ B.second)|
    change |X.raw.test (σ ∘ B.keep.spin)| * r ≤ X.coefficient *
      (r * (X.pairs.map fun ab => |pairDefect X.raw ab (σ ∘ B.keep.spin)|).prod)
    exact (mul_le_mul_of_nonneg_right (X.bound _) (abs_nonneg _)).trans_eq (by ring)

def independentDecorated {D : Trial} (H : HistoryTree 2) (c : Fin 2) : DecoratedTest D where
  raw := rawIndependentTest D H (sourcePairTest D c (sourceDefect D))
  arity_pos := by change 0 < 2; decide
  coefficient := 1
  coefficient_nonneg := zero_le_one
  pairs := [((0 : Fin 2), (1 : Fin 2))]
  distinct := by
    simp only [List.mem_singleton]
    rintro _ rfl
    change (0 : Fin 2) ≠ 1
    decide
  bound := by
    intro σ
    simp only [rawIndependentTest, pairDefect, pairMeet, sourcePairTest_abs, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    exact le_rfl

def baseDecorated {D : Trial} (X : RawTreeTest D) (hX : 0 < X.arity) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ σ, |X.test σ| ≤ B) : DecoratedTest D :=
  ⟨X, hX, B, hB, [], by simp, by simpa using h⟩

def totalPairs {D : Trial} (xs : List (DecoratedTest D)) :=
  (xs.map fun X => X.pairs.length).sum

def totalCoefficient {D : Trial} (xs : List (DecoratedTest D)) :=
  (xs.map fun X => X.coefficient).prod

theorem totalCoefficient_nonneg {D : Trial} (xs : List (DecoratedTest D)) :
    0 ≤ totalCoefficient xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons X xs ih => exact mul_nonneg X.coefficient_nonneg ih

theorem decorate_step {D : Trial} {A : SourceChoices D} {c : Fin 2} {xs ys}
    {r : ℝ × ℝ} {C : ℝ} (step : RawTerminalStep A c xs r C ys)
    (ds : List (DecoratedTest D)) (hd : ds.map DecoratedTest.raw = xs) :
    ∃ es : List (DecoratedTest D), es.map DecoratedTest.raw = ys ∧
      totalPairs es = totalPairs ds + 1 ∧ totalCoefficient es = totalCoefficient ds := by
  cases step with
  | within pre X post u hocc hpay =>
    obtain ⟨before,remainder,rfl,hpre,hr⟩ := List.map_eq_append_iff.mp hd
    obtain ⟨Y,after,rfl,hY,hpost⟩ := List.map_eq_cons_iff.mp hr
    subst X
    let Z := Y.insert (u.apply (A Y.raw.arity Y.raw.history)) c
    refine ⟨before++Z::after,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,hpre,hpost]
      rfl
    · simp only [totalPairs,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        Z,DecoratedTest.insert,List.length_cons,List.length_map]
      omega
    · simp only [totalCoefficient,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
      rfl
  | independent pre X post w hw =>
    obtain ⟨before,remainder,rfl,hpre,hr⟩ := List.map_eq_append_iff.mp hd
    obtain ⟨Y,after,rfl,hY,hpost⟩ := List.map_eq_cons_iff.mp hr
    subst X
    let Z := independentDecorated (D := D) ((A Y.raw.arity Y.raw.history).independent w) c
    refine ⟨before++Y::Z::after,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,hpre,hpost]
      rfl
    · simp only [totalPairs,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        Z,independentDecorated,List.length_cons,List.length_nil]
      omega
    · simp only [totalCoefficient,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
        Z,independentDecorated,one_mul]

theorem decorate_path {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)} {xs ys}
    {r : Fin (rankSlots cs) → ℝ} {C : ℝ} (path : RawTerminalPath A cs xs r C ys) :
    ∀ (ds : List (DecoratedTest D)), ds.map DecoratedTest.raw = xs →
      ∃ es : List (DecoratedTest D), es.map DecoratedTest.raw = ys ∧
        totalPairs es = totalPairs ds + cs.length ∧ totalCoefficient es = totalCoefficient ds := by
  induction path with
  | nil xs =>
    intro ds hd
    exact ⟨ds,hd,by simp,rfl⟩
  | cons step next ih =>
    intro ds hd
    obtain ⟨mid,hm,hn,hc⟩ := decorate_step step ds hd
    obtain ⟨es,he,hcount,hcoef⟩ := ih mid hm
    refine ⟨es,he,?_,hcoef.trans hc⟩
    simp only [List.length_cons]
    omega

theorem RawTerminalPath.arity_bound {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (RawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {c : ℝ}
    (path : RawTerminalPath A cs xs r c ys)
    (hArity : ∀ X ∈ xs, X.arity+2*cs.length ≤ 16) :
    ∀ Y ∈ ys, Y.arity ≤ 16 := by
  induction path with
  | nil _ => simpa only [List.length_nil,mul_zero,add_zero] using hArity
  | @cons color trail xs zs ys a b u v step next ih =>
    apply ih
    cases step with
    | within pre X post w ho hp =>
      intro Y hY
      rw [List.mem_append,List.mem_cons] at hY
      rcases hY with h | rfl | h
      · have := hArity Y (List.mem_append_left _ h)
        simp only [List.length_cons] at this
        omega
      · have h := hArity X (List.mem_append_right _ List.mem_cons_self)
        have ha := (Marked.addressedAppend_arity_bounds (w.apply (A X.arity X.history))).2
        change (w.apply (A X.arity X.history)).arity + 2*trail.length ≤ 16
        simp only [List.length_cons] at h
        omega
      · have := hArity Y (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        simp only [List.length_cons] at this
        omega
    | independent pre X post w hw =>
      intro Y hY
      rw [List.mem_append,List.mem_cons,List.mem_cons] at hY
      rcases hY with h | rfl | rfl | h
      · have := hArity Y (List.mem_append_left _ h)
        simp only [List.length_cons] at this
        omega
      · have := hArity Y (List.mem_append_right _ List.mem_cons_self)
        simp only [List.length_cons] at this
        omega
      · have := hArity X (List.mem_append_right _ List.mem_cons_self)
        simp only [List.length_cons] at this
        change 2+2*trail.length ≤ 16
        omega
      · have := hArity Y (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        simp only [List.length_cons] at this
        omega

end
end SKSharp.RawTape
