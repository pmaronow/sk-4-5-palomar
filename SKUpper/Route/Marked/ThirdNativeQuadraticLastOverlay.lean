module
public import SKUpper.Route.Marked.ThirdNativeQuadraticProduct
public import SKUpper.Route.Marked.ThirdNativeSplitOverlay
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelope

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route.RestorationSlopeExterior (factorSlope restFactor protectedFactor combinedFactor)
open SKUpper.Route.RestorationNative (Protection)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def restoredClipCost (D : Trial) {k : ℕ} : Protection k → ℝ
  | none => 1
  | some _ => 2 * endpointWidth D.N

theorem restoredClipCost_nonneg (D : Trial) {k : ℕ} (p : Protection k) :
    0 ≤ restoredClipCost D p := by
  cases p <;> unfold restoredClipCost endpointWidth <;> positivity

def restoredScalarCost (D : Trial) (z : Level) : ℝ :=
  min 1 (cutCost D 8 * (varianceMap D z : ℝ))

theorem restoredScalarCost_nonneg (D : Trial) (z : Level) :
    0 ≤ restoredScalarCost D z :=
  le_min zero_le_one (mul_nonneg (cutCost_nonneg D) (varianceMap D z).property.1)

theorem restoredScalarPair_abs_le_cost {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) :
    |restoredScalarPair D B color| ≤ restoredScalarCost D (pairMeet B.after.original (B.first,B.second)) :=
  le_min (restoredScalarPair_abs_le_one dom clock mass B color)
    (restoredScalarPair_abs_le_cut dom clock mass B color)

def RestoredScalarBoundsOn (D : Trial) : Prop :=
  ∀ {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2),
    |restoredScalarPair D B color| ≤ restoredScalarCost D (pairMeet B.after.original (B.first,B.second))

theorem restoredScalarBounds_of_clocks {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : RestoredScalarBoundsOn D :=
  fun B color => restoredScalarPair_abs_le_cost dom clock mass B color

private theorem restoredRestValue_plain {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (B : AddressedAppend X.history)
    (ha : X.first.1 ≠ X.first.2) (hb : X.second.1 ≠ X.second.2) :
    |restoredRestValue (restFactor (D := D) X true) B| ≤ restoredCubeRoots D
      (pairMeet X.history.original X.first) (pairMeet X.history.original X.second)
      (pairMeet B.after.original (B.first,B.second)) := by
  have h := restoredRestValue_triple dom endpoint X B ha hb (fun _ => 1) zero_le_one (fun _ => by simp)
  let G : SourceTest D X.arity → SplitRawTreeTest D := fun f => ⟨X.arity,X.history,fun _ => 1,f⟩
  have e : (fun σ : Fin X.arity → SourceSpin D => (1 : ℝ) * appendRestMoment X true σ) =
      appendRestMoment (D := D) X true := funext fun _ => one_mul _
  have v := congrArg (fun f => |restoredRestValue (G f) B|) e
  exact (v.symm.le.trans h).trans_eq (one_mul _)

theorem factorSlope_last_overlay {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (scalar : RestoredScalarBoundsOn D)
    (endpoint : PhysicalSourceEndpointStatement) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (protect : Protection k) (X : ConnectedSummand H)
    (ha : X.first.1 ≠ X.first.2) (hb : X.second.1 ≠ X.second.2) (hk : X.arity ≤ 16)
    (W : ℝ) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (gn : ∀ r, 0 ≤ g r) {M : ℝ}
    (bound : ∀ r, g r ≤ M)
    (hprice : ∀ w, occupiedMove D X.history.skeleton w →
      let B := w.apply (A X.arity X.history)
      let z := pairMeet B.after.original (B.first,B.second)
      |W * moveCDF D X.history.skeleton w| * (restoredScalarCost D z *
        (restoredClipCost D protect * restoredCubeRoots D
          (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) z)) ≤ g (moveRankPair w)) :
    |W * factorSlope D A protect 1 true X| ≤
      |incidentVariance D / 2| * (3 * (2048 * ∫ r, g r ∂(overlayRanks D).prod (overlayRanks D))) := by
  let a := pairMeet X.history.original X.first
  let b := pairMeet X.history.original X.second
  let F (w : WithinMove X.history.vertices X.arity) := w.apply (A X.arity X.history)
  let s (w : WithinMove X.history.vertices X.arity) := restoredScalarPair D (F w) 1
  let z (w : WithinMove X.history.vertices X.arity) := pairMeet (F w).after.original ((F w).first,(F w).second)
  let J := 2048 * ∫ r, g r ∂(overlayRanks D).prod (overlayRanks D)
  have Jn : 0 ≤ J := mul_nonneg (by norm_num) (integral_nonneg gn)
  have integrate (P : WithinMove X.history.vertices X.arity → ℝ)
      (read : ∀ w, |P w| ≤ restoredClipCost D protect * restoredCubeRoots D a b (z w)) :
      |W * withinMoveIntegral (D := D) X.history (fun w => s w * P w)| ≤ J := by
    rw [← withinMoveIntegral_const_mulV4]
    apply within_integral_overlay X.history hk _ g gm gn bound
    intro w hw
    have hs : |s w| ≤ restoredScalarCost D (z w) := scalar (F w) 1
    calc
      |moveCDF D X.history.skeleton w * (W * (s w * P w))| =
          |W * moveCDF D X.history.skeleton w| * (|s w| * |P w|) := by
        simp only [abs_mul]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (mul_le_mul hs (read w) (abs_nonneg _) (restoredScalarCost_nonneg D _))
        (abs_nonneg _)).trans (hprice w hw)
  have hinc : 0 ≤ |incidentVariance D / 2| := abs_nonneg _
  have norm := Marked.rawNormalizationV4
  cases protect with
  | none =>
    rw [factorSlope,restoredEndpoint_single_eq dom A (restFactor X true) 1 rfl]
    change |W * (incidentVariance D / 2 * withinMoveIntegral _ (fun w => s w * restoredRestValue (restFactor X true) (F w)))| ≤ _
    rw [mul_left_comm W, abs_mul]
    apply mul_le_mul_of_nonneg_left _ hinc
    have I := integrate (fun w => restoredRestValue (restFactor X true) (F w)) (fun w => by
      simpa only [restoredClipCost,one_mul,a,b,z] using restoredRestValue_plain dom endpoint X (F w) ha hb)
    exact I.trans (by change J ≤ 3 * J; linarith only [Jn])
  | some p =>
    obtain ⟨q,i,j⟩ := p
    let Xr : SplitRawTreeTest D := restFactor X true
    let Xp : SplitRawTreeTest D := protectedFactor X q i j true
    let Xc : SplitRawTreeTest D := combinedFactor X q i j true
    let P (w : WithinMove X.history.vertices X.arity) := restoredRestValue Xc (F w)
    let Q (w : WithinMove X.history.vertices X.arity) := restoredRestValue Xp (F w) * unrestoredRestValue Xr
    let R (w : WithinMove X.history.vertices X.arity) := unrestoredRestValue Xp * restoredRestValue Xr (F w)
    have I := integrate P (fun w => restoredRestValue_triple dom endpoint X (F w) ha hb
      (fun σ => rawProtectedTest D q true (σ (X.original i)) (σ (X.original j)))
      (restoredClipCost_nonneg D (some (q,i,j))) (fun σ => rawProtectedTest_abs_le D q true _ _))
    have J₁ := integrate Q (fun w => protectedAppend_product_abs_le dom endpoint X (F w) ha hb q i j)
    have J₂ := integrate R (fun w => by
      have hr : |restoredRestValue Xr (F w)| ≤ restoredCubeRoots D a b (z w) :=
        restoredRestValue_plain dom endpoint X (F w) ha hb
      dsimp only [R]
      rw [abs_mul]
      exact mul_le_mul (unrestoredRestValue_abs_le dom Xp
        (fun σ => rawProtectedTest_abs_le D q true _ _)) hr (abs_nonneg _)
        (restoredClipCost_nonneg D (some (q,i,j))))
    let Ival := withinMoveIntegral (D := D) X.history (fun w => s w * P w)
    let Jval := withinMoveIntegral (D := D) X.history (fun w => s w * Q w)
    let Kval := withinMoveIntegral (D := D) X.history (fun w => s w * R w)
    have hE : factorSlope D A (some (q,i,j)) 1 true X =
        (incidentVariance D / 2) * (Ival - (Jval + Kval)) := by
      rw [factorSlope,restoredEndpoint_single_eq dom A Xc 1 rfl,
        restoredEndpoint_pair_eq norm dom A Xp Xr 1 rfl rfl]
      have pq (w : WithinMove X.history.vertices X.arity) :
          (s w * restoredRestValue Xp (F w)) * unrestoredRestValue Xr = s w * Q w := mul_assoc _ _ _
      have pr (w : WithinMove X.history.vertices X.arity) :
          unrestoredRestValue Xp * (s w * restoredRestValue Xr (F w)) = s w * R w := mul_left_comm _ _ _
      simp only [← mul_sub]
      congr 1
      change Ival - (withinMoveIntegral _ (fun w => (s w * restoredRestValue Xp (F w)) * unrestoredRestValue Xr) +
        withinMoveIntegral _ (fun w => unrestoredRestValue Xp * (s w * restoredRestValue Xr (F w)))) = _
      simp only [pq,pr,Jval,Kval]
    rw [hE,mul_left_comm W,abs_mul]
    apply mul_le_mul_of_nonneg_left _ hinc
    rw [mul_sub,mul_add]
    change |W * Ival - (W * Jval + W * Kval)| ≤ 3 * J
    have tri := abs_sub (W * Ival) (W * Jval + W * Kval)
    have trj := abs_add_le (W * Jval) (W * Kval)
    change |W * Ival| ≤ J at I
    change |W * Jval| ≤ J at J₁
    change |W * Kval| ≤ J at J₂
    linarith only [I,J₁,J₂,tri,trj]

end SKUpper.Route.MarkedHeat.ThirdNative
