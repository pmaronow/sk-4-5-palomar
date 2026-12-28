module
public import SKUpper.Route.Marked.ThirdNativeIndependent
public import SKUpper.Route.Marked.ThirdNativeQuadraticScalar
public import SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.Route.BothFreshFingerprint
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private SKUpper.Route.pairMeet_keep from SKUpper.Route.BothFreshFingerprint
open SKUpper.Route.RestorationSlopeExterior (restFactor protectedFactor combinedFactor)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def pairDefect (D : Trial) {k : ℕ} (G : OriginalTree k) (ab : Fin k × Fin k) : SourceTest D k :=
  fun σ => restoredDefect D true (pairMeet G ab) (σ ab.1) (σ ab.2)

def restoredCubeRoots (D : Trial) (a b c : Level) : ℝ :=
  (cube D a) ^ (1/3:ℝ) * ((cube D b) ^ (1/3:ℝ) * (cube D c) ^ (1/3:ℝ))

theorem restoredCubeRoots_nonneg (D : Trial) (a b c : Level) :
    0 ≤ restoredCubeRoots D a b c := by
  have h (z : Level) : 0 ≤ cube D z := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  exact mul_nonneg (Real.rpow_nonneg (h a) _)
    (mul_nonneg (Real.rpow_nonneg (h b) _) (Real.rpow_nonneg (h c) _))

theorem physical_two_plus_one {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l)
    (a b : Fin k × Fin k) (c : Fin l × Fin l) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) (hc : c.1 ≠ c.2)
    (f : SourceTest D k) (g : SourceTest D l) {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ σ, |f σ| ≤ F) (hg : ∀ σ, |g σ| ≤ G) :
    |originalTestValue D (sourceFace 0 1) H.original
      (fun σ => f σ * (pairDefect D H.original a σ * pairDefect D H.original b σ)) *
      originalTestValue D (sourceFace 0 1) J.original
        (fun σ => g σ * pairDefect D J.original c σ)| ≤
      (F * G) * restoredCubeRoots D (pairMeet H.original a) (pairMeet H.original b) (pairMeet J.original c) := by
  let ar : Bool → ℕ := fun i => if i then l else k
  let hist : ∀ i, HistoryTree (ar i) := fun i => match i with
    | false => H
    | true => J
  let p : Fin 3 → Bool := Fin.cases false (Fin.cases false (fun _ => true))
  let e : ∀ j, Fin (ar (p j)) × Fin (ar (p j)) := fun i =>
    Fin.cases a (Fin.cases b (fun _ => c)) i
  let tests : ∀ i, SourceTest D (ar i) := fun i => match i with
    | false => fun σ => f σ * (pairDefect D H.original a σ * pairDefect D H.original b σ)
    | true => fun σ => g σ * pairDefect D J.original c σ
  have hneq (i : Fin 3) : (e i).1 ≠ (e i).2 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hx := physical_product_three dom endpoint ar hist p (fun i => (e i).1) (fun i => (e i).2)
    hneq tests (mul_nonneg hF hG) (fun σ => by
      simp only [Fintype.prod_bool,tests,p,Fin.isValue,abs_mul]
      change (|g (σ true)| * |pairDefect D J.original c (σ true)|) *
        (|f (σ false)| * (|pairDefect D H.original a (σ false)| *
        |pairDefect D H.original b (σ false)|)) ≤ _
      let m := |pairDefect D H.original a (σ false)| *
        (|pairDefect D H.original b (σ false)| * |pairDefect D J.original c (σ true)|)
      change _ ≤ F * G * m
      calc
        _ = (|f (σ false)| * |g (σ true)|) * m := by dsimp [m]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (hf _) (hg _) (abs_nonneg _) hF) (by dsimp [m]; positivity))
  rw [Fintype.prod_bool, mul_comm] at hx
  exact hx

theorem unrestoredRestValue_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (X : SplitRawTreeTest D) {M : ℝ}
    (bd : ∀ σ, |X.restTest σ| ≤ M) : |unrestoredRestValue X| ≤ M := by
  have : IsProbabilityMeasure (spinLaw D X.history) := spinLaw_probability dom X.history
  rw [unrestoredRestValue,← spinLaw_value]
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := spinLaw D X.history) (f := X.restTest)
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using bd σ)
  simpa only [probReal_univ, mul_one] using h

theorem pairMeet_oldInsert {k : ℕ} {H : HistoryTree k} (W : AddressedAppend H)
    (e : Fin k × Fin k) : pairMeet W.after.original (W.keep.spin e.1,W.keep.spin e.2) =
      pairMeet H.original e :=
  SKUpper.Route.pairMeet_keep W _ _

theorem restoredRestValue_triple {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (W : AddressedAppend X.history)
    (ha : X.first.1 ≠ X.first.2) (hb : X.second.1 ≠ X.second.2)
    (F : SourceTest D X.arity) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ σ, |F σ| ≤ M) :
    |restoredRestValue (⟨X.arity,X.history,fun _ => 1,
      fun σ => F σ * appendRestMoment X true σ⟩ : SplitRawTreeTest D) W| ≤
      M * restoredCubeRoots D (pairMeet X.history.original X.first) (pairMeet X.history.original X.second)
        (pairMeet W.after.original (W.first,W.second)) := by
  let a : Fin 3 → Fin W.arity := ![W.keep.spin X.first.1,W.keep.spin X.second.1,W.first]
  let b : Fin 3 → Fin W.arity := ![W.keep.spin X.first.2,W.keep.spin X.second.2,W.second]
  let f : SourceTest D W.arity := fun σ => F (σ ∘ W.keep.spin)
  have ne (i : Fin 3) : a i ≠ b i := by
    fin_cases i
    · exact W.keep.spin_injective.ne ha
    · exact W.keep.spin_injective.ne hb
    · exact W.distinct
  have hζ : sourceFace 0 1 = sourceAxis (fun _ => 0) 1 1 := by
    funext t
    fin_cases t <;> simp [sourceAxis,sourceFace,sourceParameter,projIcc,Fin.isValue]
  have h := physical_triple_bound endpoint dom (Nat.zero_lt_of_lt W.first.isLt) W.after.original a b ne f hM (fun _ => hF _)
  dsimp only at h
  rw [← hζ,show pairMeet W.after.original (a 0,b 0) = pairMeet X.history.original X.first from pairMeet_oldInsert W X.first,
    show pairMeet W.after.original (a 1,b 1) = pairMeet X.history.original X.second from pairMeet_oldInsert W X.second] at h
  change |originalTestValue D (sourceFace 0 1) W.after.original _| ≤ _
  convert h using 2
  congr 1
  · funext σ
    change (F (σ ∘ W.keep.spin) * (_ * _)) * _ = _
    simp only [restoredDefect,ite_true,mul_assoc]
    rfl
  · rfl

theorem protectedAppend_product_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (W : AddressedAppend X.history)
    (ha : X.first.1 ≠ X.first.2) (hb : X.second.1 ≠ X.second.2)
    (q : Level) (i j : Fin k) :
    |restoredRestValue (protectedFactor (D := D) X q i j true) W * unrestoredRestValue (restFactor (D := D) X true)| ≤
      (2 * endpointWidth D.N) *
        restoredCubeRoots D (pairMeet X.history.original X.first) (pairMeet X.history.original X.second)
          (pairMeet W.after.original (W.first,W.second)) := by
  rw [mul_comm,unrestoredRestValue,restoredRestValue]
  have h := physical_two_plus_one dom endpoint X.history W.after X.first X.second (W.first,W.second)
    ha hb W.distinct (fun _ => 1) (fun σ => rawProtectedTest D q true
      (σ (W.keep.spin (X.original i))) (σ (W.keep.spin (X.original j))))
    zero_le_one (by unfold endpointWidth; positivity) (fun _ => by simp)
    (fun σ => rawProtectedTest_abs_le D q true _ _)
  change |originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X true) *
    originalTestValue D (sourceFace 0 1) W.after.original _| ≤ _
  have hf : (fun σ => (1 : ℝ) * (pairDefect D X.history.original X.first σ *
      pairDefect D X.history.original X.second σ)) = appendRestMoment X true := by
    funext σ
    simp only [one_mul,appendRestMoment,pairDefect,pairMeet]
  rw [hf, one_mul] at h
  exact h

end SKUpper.Route.MarkedHeat.ThirdNative
