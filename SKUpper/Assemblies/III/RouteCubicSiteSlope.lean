module
public import SKUpper.Assemblies.III.RouteCubicSiteSupportedHistories
public import SKUpper.Route.RestorationNativeSections
import all SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
import all SKUpper.Assemblies.III.RouteCubicSiteJet
import all SKUpper.Route.SplitIndependentRankKernel
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule (history_arity_pos)
open PrivateForkGeometry (withinMoveSectionTestsV6)
open RestorationNative (Protection)
open private site_product_change from SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
open private restoredDefect_abs_le from SKUpper.Route.SplitIndependentRankKernel
open private PairedSiteWithinMoveAEV6.mono abs_source_prefactor withinMoveIntegral_congr
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private SKUpper.Route.withinMoveAE_paid_supported from
  SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
open private jetBudget_nonneg from SKUpper.Assemblies.III.RouteCubicSiteJet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def restMomentFactor {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) :
    Factor D :=
  ⟨X.arity,X.history,fun _ => 1,appendRestMoment X false,appendRestMoment X true⟩

def protectedFactor {D : Trial} {k : ℕ} (H : HistoryTree k) (q : Level) (i j : Fin k) :
    Factor D :=
  ⟨k,H,fun _ => 1,fun σ => rawProtectedTest D q false (σ i) (σ j),
    fun σ => rawProtectedTest D q true (σ i) (σ j)⟩

def protectedMomentFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (q : Level) (i j : Fin k) : Factor D :=
  let F := protectedFactor (D := D) X.history q (X.original i) (X.original j)
  ⟨X.arity,X.history,fun _ => 1,fun σ => F.rest σ * appendRestMoment X false σ,
    fun σ => F.full σ * appendRestMoment X true σ⟩

private theorem protectedFactor_bound {D : Trial} (hN : 2 ≤ D.N) {k : ℕ}
    (H : HistoryTree k) (q : Level) (i j : Fin k) :
    FactorBound 2 (protectedFactor (D := D) H q i j) := by
  exact ⟨history_arity_pos H, (fun _ => by change |(1 : ℝ)| ≤ _; norm_num),
    (fun σ => abs_protectedTest_le_two D q false (σ i) (σ j)),
    (fun σ => abs_protectedTest_le_two D q true (σ i) (σ j)),
    (fun σ => abs_protectedTest_sub hN q (σ i) (σ j))⟩

private theorem restMomentFactor_bound {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hN : 2 ≤ D.N) (hterminal : (1 : Level) ∉ freeSupport D) (X : ConnectedSummand H)
    (hfirst : pairMeet X.history.original X.first = 0 ∨
      pairMeet X.history.original X.first ∈ freeSupport D)
    (hsecond : pairMeet X.history.original X.second = 0 ∨
      pairMeet X.history.original X.second ∈ freeSupport D) :
    FactorBound 8 (restMomentFactor (D := D) X) := by
  let z := pairMeet X.history.original
  let f (full : Bool) (ab : Fin X.arity × Fin X.arity) (σ : Fin X.arity → SourceSpin D) :=
    restoredDefect D full (z ab) (σ ab.1) (σ ab.2)
  have absM (full : Bool) (σ : Fin X.arity → SourceSpin D) : |appendRestMoment X full σ| ≤ 4 := by
    change |f full X.first σ * f full X.second σ| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (restoredDefect_abs_le hN full _ _ _) (restoredDefect_abs_le hN full _ _ _)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine ⟨history_arity_pos X.history, (fun _ => by change |(1 : ℝ)| ≤ _; norm_num),
    (fun σ => (absM false σ).trans (by norm_num)), (fun σ => (absM true σ).trans (by norm_num)),?_⟩
  intro σ
  change |f false X.first σ * f false X.second σ - f true X.first σ * f true X.second σ| ≤ _
  exact (site_product_change (restoredDefect_abs_le hN false _ _ _) (restoredDefect_abs_le hN true _ _ _)
    (abs_restoredDefect_sub hN hterminal hfirst _ _) (abs_restoredDefect_sub hN hterminal hsecond _ _)).trans_eq
    (by ring)

private theorem protectedMomentFactor_bound {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hN : 2 ≤ D.N) (hterminal : (1 : Level) ∉ freeSupport D) (X : ConnectedSummand H)
    (q : Level) (i j : Fin k)
    (hfirst : pairMeet X.history.original X.first = 0 ∨
      pairMeet X.history.original X.first ∈ freeSupport D)
    (hsecond : pairMeet X.history.original X.second = 0 ∨
      pairMeet X.history.original X.second ∈ freeSupport D) :
    FactorBound 32 (protectedMomentFactor (D := D) X q i j) := by
  let P := protectedFactor (D := D) X.history q (X.original i) (X.original j)
  let R := restMomentFactor (D := D) X
  have hP := protectedFactor_bound hN X.history q (X.original i) (X.original j)
  have hR := restMomentFactor_bound hN hterminal X hfirst hsecond
  refine ⟨history_arity_pos X.history, (fun _ => by change |(1 : ℝ)| ≤ _; norm_num), ?_, ?_, ?_⟩
  · intro σ
    change |P.rest σ * R.rest σ| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hP.2.2.1 σ) (hR.2.2.1 σ) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro σ
    change |P.full σ * R.full σ| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hP.2.2.2.1 σ) (hR.2.2.2.1 σ) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro σ
    change |P.rest σ * R.rest σ - P.full σ * R.full σ| ≤ _
    exact (site_product_change (hP.2.2.1 σ) (hR.2.2.2.1 σ)
      (hP.2.2.2.2 σ) (hR.2.2.2.2 σ)).trans_eq (by ring)

def slopeRead {D : Trial} {k : ℕ} {H : HistoryTree k} (A : SourceChoices D)
    (protect : Protection k) (full : Bool) (X : ConnectedSummand H) : ℝ :=
  let J := fun fs => splitSourceJet A 1 full [1] (fs.map (Factor.read full))
  match protect with
  | none => J [restMomentFactor X]
  | some (q,i,j) => J [protectedMomentFactor X q i j] -
      J [protectedFactor X.history q (X.original i) (X.original j), restMomentFactor X]

def slopePayoff {D : Trial} {k : ℕ} (A : SourceChoices D) (C : ConnectedAppends D k)
    (left right : Fin k) (protect : Protection k) (full : Bool)
    (u : C.FirstChoice) (v : C.SecondChoice u) : ℝ :=
  let X := C.summand u v
  scalarSourceCumulant D X left right * slopeRead A protect full X

structure SlopeSections {D : Trial} {k : ℕ} (A : SourceChoices D) (C : ConnectedAppends D k)
    (left right : Fin k) (protect : Protection k) : Prop where
  inner : ∀ full (u : C.FirstChoice),
    RankedSourceIntegrable D (u.apply C.first).after.skeleton
      (withinMoveSectionTestsV6 (slopePayoff A C left right protect full u))
  outer : ∀ full, RankedSourceIntegrable D C.base.skeleton
    (withinMoveSectionTestsV6 (fun u =>
      withinMoveIntegral (D := D) (u.apply C.first).after (slopePayoff A C left right protect full u)))

def slopeBudget (β : ℝ) : ℝ := β^4 * (73 * (157 * (12 * jetBudget β 18 1 32)))

private theorem abs_slopeRead_sub {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hterminal : (1 : Level) ∉ freeSupport D)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (sections : ∀ fs, RankSections A [1] fs)
    {k : ℕ} {H : HistoryTree k} (protect : Protection k) (X : ConnectedSummand H)
    (size : X.arity ≤ 8) (hX : SupportedHistory D X.history)
    (hfirst : X.first.1 ≠ X.first.2) (hsecond : X.second.1 ≠ X.second.2) :
    |slopeRead A protect false X - slopeRead A protect true X| ≤
      2 * jetBudget D.β 18 1 32 / (D.N : ℝ) := by
  let B := jetBudget D.β 18 1 32
  have hB : 0 ≤ B := jetBudget_nonneg _ _ _ (by norm_num)
  have hN : 0 ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have hf := hX.meet hfirst
  have hs := hX.meet hsecond
  have hR := (restMomentFactor_bound dom.2.1 hterminal X hf hs).mono (show (8:ℝ) ≤ 32 by norm_num)
  have compare (fs : List (Factor D)) (tests : ∀ Y ∈ fs, FactorBound 32 Y)
      (hist : ∀ Y ∈ fs, SupportedHistory D Y.history)
      (cap : (fs.map Factor.arity).sum + 2 ≤ 18) :
      |splitSourceJet A 1 false [1] (fs.map (Factor.read false)) -
        splitSourceJet A 1 true [1] (fs.map (Factor.read true))| ≤ B / (D.N : ℝ) :=
    abs_splitSourceJet_sub_le dom hterminal A realized (sections fs)
      (supportedMeets_of_supportedHistories hterminal realized hist) .root 18 (by norm_num) tests cap
  cases protect with
  | none =>
    unfold slopeRead
    apply (compare [restMomentFactor X] (by simpa using hR) (by simpa [restMomentFactor] using hX) ?_).trans
    · exact div_le_div_of_nonneg_right (by dsimp [B]; linarith) hN
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, restMomentFactor]
      omega
  | some p =>
    obtain ⟨q,i,j⟩ := p
    let F := protectedFactor (D := D) X.history q (X.original i) (X.original j)
    let C := protectedMomentFactor (D := D) X q i j
    have hF := (protectedFactor_bound dom.2.1 X.history q (X.original i) (X.original j)).mono
      (show (2:ℝ) ≤ 32 by norm_num)
    have hC := protectedMomentFactor_bound dom.2.1 hterminal X q i j hf hs
    have one := compare [C] (by simpa [C] using hC) (by simpa [C,protectedMomentFactor] using hX) (by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,C,protectedMomentFactor]
      omega)
    have two := compare [F,restMomentFactor X] (by simp [F,hF,hR])
      (by simpa [F,protectedFactor,restMomentFactor] using And.intro hX hX) (by
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          F,protectedFactor,restMomentFactor]
        omega)
    simp only [slopeRead]
    rw [sub_sub_sub_comm]
    exact ((abs_sub _ _).trans (add_le_add one two)).trans_eq (by dsimp [B]; ring)

private theorem abs_sourcePrefactor_site {D : Trial} (hasProtected : Bool) :
    |sourcePrefactor D hasProtected| ≤ D.β^4 := by
  cases hasProtected
  · have h := pow_le_pow_left₀ (Marked.incidentVariance_nonneg D) (incidentVariance_le_beta_sq D) 2
    simp only [sourcePrefactor, Bool.false_eq_true, ite_false,mul_one,abs_of_nonneg (show
      0 ≤ incidentVariance D ^ 2 / 8 by positivity)]
    nlinarith [sq_nonneg (incidentVariance D)]
  · exact abs_source_prefactor D

theorem abs_slopeCoefficient_sub {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hterminal : (1 : Level) ∉ freeSupport D)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (splitSections : ∀ fs, RankSections A [1] fs) {k : ℕ} (hk : k ≤ 4)
    (C : ConnectedAppends D k) (supported : SupportedHistory D C.base)
    (left right : Fin k) (protect : Protection k) (hasProtected : Bool)
    (sections : SlopeSections A C left right protect) :
    |sourcePrefactor D hasProtected * C.integral (slopePayoff A C left right protect false) -
      sourcePrefactor D hasProtected * C.integral (slopePayoff A C left right protect true)| ≤
      slopeBudget D.β / (D.N : ℝ) := by
  let M := 12 * jetBudget D.β 18 1 32 / (D.N : ℝ)
  have hM : 0 ≤ M := by
    have h := jetBudget_nonneg D.β 18 1 (B := 32) (by norm_num)
    dsimp [M]
    positivity
  have first := withinMoveAE_paid_supported (D := D) C.base (Fin.pos left)
  have bound (u : C.FirstChoice) (hu : PaidWithin D C.base u) :
      PairedSiteWithinMoveAEV6 D (u.apply C.first).after (fun v =>
        |slopePayoff A C left right protect false u v - slopePayoff A C left right protect true u v| ≤ M) := by
    let U := u.apply C.first
    have hU := supported.after hterminal C.firstGeometry u hu
    refine (withinMoveAE_paid_supported U.after (Fin.pos U.first)).mono fun v hv => ?_
    let V := v.apply (C.second u)
    let X := C.summand u v
    have hV := hU.after hterminal (C.secondGeometry u) v hv
    have kU := (Marked.addressedAppend_arity_bounds U).2
    have kV := (Marked.addressedAppend_arity_bounds V).2
    have hP := abs_slopeRead_sub dom hterminal realized splitSections protect X
      (show X.arity ≤ 8 from by change V.arity ≤ 8; omega) hV
      (fun h => U.distinct (V.keep.spin_injective h)) V.distinct
    have hS := activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1
      Marked.trialVarianceTransportV4 dom X left right
    simp only [slopePayoff,← mul_sub,abs_mul]
    exact (mul_le_mul hS hP (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [M]; ring)
  have kBound {j : ℕ} {r : ℝ} (hj : (j : ℝ) ≤ r) :
      4 * (j : ℝ)^2 + 2 * j + 1 ≤ 4 * r^2 + 2 * r + 1 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) hj 2
    linarith only [hj,hsq]
  have outerPoint := first.mono (Q := fun u =>
      |withinMoveIntegral (D := D) (u.apply C.first).after (slopePayoff A C left right protect false u) -
        withinMoveIntegral (D := D) (u.apply C.first).after (slopePayoff A C left right protect true u)| ≤
        157 * M) (fun u hu => by
      have hU : ((u.apply C.first).arity : ℝ) ≤ 6 := by
        exact_mod_cast (show (u.apply C.first).arity ≤ 6 from
          ((Marked.addressedAppend_arity_bounds (u.apply C.first)).2).trans (by omega))
      have hi := abs_withinMoveIntegral_sub_le _ (Fin.pos (u.apply C.first).first)
        (sections.inner false u) (sections.inner true u) hM (bound u hu)
      exact hi.trans (mul_le_mul_of_nonneg_right
        ((kBound hU).trans_eq (by norm_num)) hM))
  have ho := abs_withinMoveIntegral_sub_le _ (Fin.pos left) (sections.outer false)
    (sections.outer true) (mul_nonneg (by norm_num) hM) outerPoint
  have ho' : |C.integral (slopePayoff A C left right protect false) -
      C.integral (slopePayoff A C left right protect true)| ≤ 73 * (157 * M) := by
    refine ho.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hM))
    exact (kBound (show ((k : ℝ) ≤ 4) from by exact_mod_cast hk)).trans_eq (by norm_num)
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (abs_sourcePrefactor_site hasProtected) ho' (abs_nonneg _) (by positivity)).trans_eq (by
    dsimp [slopeBudget,M]
    ring)

end SKUpper.Route.CubicSite
