module
public import SKUpper.Route.Marked.ThirdNativeThreeInserts
public import SKUpper.Route.Marked.ThirdNativeFactorAllocation
import all SKUpper.Route.BothFreshFingerprint
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.Route.pairMeet_keep from SKUpper.Route.BothFreshFingerprint

abbrev EndPair (k : ℕ) := Fin k × Fin k

def transportedPair {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H) (xy : EndPair k) : EndPair U.arity :=
  (U.keep.spin xy.1,U.keep.spin xy.2)

def bitSlot (D : Trial) {k : ℕ} (c : Fin 2) (e : Option (EndPair k)) (σ : Fin k → SourceSpin D) : ℝ :=
  e.elim 1 fun p => sourceProbeFeature D c (σ p.1) * sourceProbeFeature D c (σ p.2)

def restSlot (D : Trial) {k : ℕ} (H : HistoryTree k) (e : Option (EndPair k)) (σ : Fin k → SourceSpin D) : ℝ :=
  e.elim 1 fun p => |restoredDefect D true (pairMeet H.original p) (σ p.1) (σ p.2)|

theorem restSlot_nonneg (D : Trial) {k : ℕ} (H : HistoryTree k) (e : Option (EndPair k)) (σ) :
    0 ≤ restSlot D H e σ := by cases e <;> first | exact zero_le_one | exact abs_nonneg _

theorem bitSlot_transport (D : Trial) {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (c : Fin 2) (e : Option (EndPair k)) (σ) :
    bitSlot D c (e.map (transportedPair U)) σ = bitSlot D c e (σ ∘ U.keep.spin) := by cases e <;> rfl

theorem restSlot_transport (D : Trial) {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (e : Option (EndPair k)) (σ) :
    restSlot D U.after (e.map (transportedPair U)) σ = restSlot D H e (σ ∘ U.keep.spin) := by
  cases e with
  | none => rfl
  | some p =>
    exact congrArg (fun z => |restoredDefect D true z (σ (U.keep.spin p.1)) (σ (U.keep.spin p.2))|)
      (SKUpper.Route.pairMeet_keep U p.1 p.2)

structure FactorTests (D : Trial) (original : Level) (color : Fin 3 → Fin 2) where
  raw : SplitRawTreeTest D
  pos : 0 < raw.arity
  tag : Option (EndPair raw.arity)
  tagMeet : ∀ p ∈ tag, pairMeet raw.history.original p = original
  slots : Fin 3 → Option (EndPair raw.arity)
  distinct : ∀ i p, slots i = some p → p.1 ≠ p.2
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  scalar : ∀ σ, raw.scalarTest σ =
    bitSlot D 0 tag σ * ∏ i, bitSlot D (color i) (slots i) σ
  rest : ∀ σ, |raw.restTest σ| ≤ rate * ∏ i, restSlot D raw.history (slots i) σ

private theorem upd_prod {α : Type} (f : Fin 3 → α) (test : Fin 3 → α → ℝ)
    (i : Fin 3) (v : α) (empty : test i (f i) = 1) :
    (∏ j, test j (Function.update f i v j)) = (∏ j, test j (f j)) * test i v := by
  classical
  have h (j : Fin 3) : test j (Function.update f i v j) =
      Function.update (fun j => test j (f j)) i (test i v) j := by
    by_cases h : j=i <;> simp [h,Function.update_of_ne]
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => test j (f j)) (Finset.mem_univ i),empty,one_mul,mul_comm,Finset.sdiff_singleton_eq_erase]

def FactorTests.insert {D : Trial} {p : Level} {color : Fin 3 → Fin 2} (X : FactorTests D p color)
    (U : AddressedAppend X.raw.history) (i : Fin 3) (empty : X.slots i = none) : FactorTests D p color where
  raw := X.raw.insert U (color i) true
  pos := Nat.zero_lt_of_lt U.first.isLt
  tag := X.tag.map (transportedPair U)
  tagMeet := by
    intro e he
    change X.tag.map (transportedPair U) = some e at he
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
    exact (SKUpper.Route.pairMeet_keep U q.1 q.2).trans (X.tagMeet q hq)
  slots := Function.update (fun j => (X.slots j).map (transportedPair U)) i (some (U.first,U.second))
  distinct := by
    intro j q h
    by_cases hi : j=i
    · subst j
      rw [Function.update_self] at h
      exact Option.some.inj h ▸ U.distinct
    · rw [Function.update_of_ne hi] at h
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      exact U.keep.spin_injective.ne (X.distinct j a ha)
  rate := X.rate
  rate_nonneg := X.rate_nonneg
  scalar := by
    intro σ
    dsimp only [SplitRawTreeTest.insert] at σ ⊢
    rw [upd_prod (fun j => (X.slots j).map (transportedPair U)) (fun j e => bitSlot D (color j) e σ) i (some (U.first,U.second)) (by rw [empty]; rfl)]
    simp only [bitSlot_transport]
    change X.raw.scalarTest (σ ∘ U.keep.spin) *
      (sourceProbeFeature D (color i) (σ U.first) * sourceProbeFeature D (color i) (σ U.second) * 1) = _
    rw [X.scalar]
    simp only [bitSlot,Option.elim_some,mul_one,mul_assoc]
  rest := by
    intro σ
    dsimp only [SplitRawTreeTest.insert] at σ ⊢
    rw [upd_prod (fun j => (X.slots j).map (transportedPair U)) (fun _ e => restSlot D U.after e σ) i (some (U.first,U.second)) (by rw [empty]; rfl)]
    simp only [restSlot_transport]
    change |X.raw.restTest (σ ∘ U.keep.spin) * restoredDefect D true
      (pairMeet U.after.original (U.first,U.second)) (σ U.first) (σ U.second)| ≤ _
    rw [abs_mul]
    simpa only [restSlot,Option.elim_some,mul_assoc] using (mul_le_mul_of_nonneg_right (X.rest (σ ∘ U.keep.spin))
      (abs_nonneg (restoredDefect D true (pairMeet U.after.original (U.first,U.second)) (σ U.first) (σ U.second))))

end SKUpper.Route.MarkedHeat.ThirdNative
