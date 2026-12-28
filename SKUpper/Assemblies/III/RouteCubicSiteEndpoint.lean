module
public import SKUpper.Assemblies.III.RouteCubicSiteSlope
public import SKUpper.Assemblies.III.ActiveRowCoefficientRestoration
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.RouteCubicSiteJet
import all SKUpper.Assemblies.III.RouteCubicSiteSlope
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace SKUpper.Route.CubicSite

open private terminal_not_supported from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private jetBudget_nonneg from SKUpper.Assemblies.III.RouteCubicSiteJet
open private protectedFactor_bound from SKUpper.Assemblies.III.RouteCubicSiteSlope

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

structure EndpointRankData {D : Trial} (A : SourceChoices D) : Prop where
  split : ∀ (moves : List (Fin 2)) (fs : List (Factor D)), moves.length ≤ 3 → RankSections A moves fs
  one : ∀ p, prescribedOriginal D p → ∀ h : Nonempty (singleForkAppendsChoice D p),
    SlopeSections A (Classical.choice h).val 0 1 none
  pair : ∀ p q, orderedOriginals D p q → ∀ h : Nonempty (protectedAppendsChoice D p q),
    SlopeSections A (Classical.choice h).val 0 1 (some (q,2,3))

def EndpointRankDataStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ h : Nonempty (realizedChoices D), EndpointRankData (Classical.choice h).val

def SlopeComparison {D : Trial} {k : ℕ} (A : SourceChoices D) (C : ConnectedAppends D k)
    (left right : Fin k) (protect : RestorationNative.Protection k) : Prop :=
  ∃ E : ConnectedAppends D k, E.base = C.base ∧ SlopeSections A E left right protect ∧
    ∀ full, C.integral (slopePayoff A C left right protect full) =
      E.integral (slopePayoff A E left right protect full)

structure ScheduledEndpointRankData {D : Trial} (A : SourceChoices D) : Prop where
  split : ∀ (moves : List (Fin 2)) (fs : List (Factor D)), moves.length ≤ 3 → RankSections A moves fs
  one : ∀ p, prescribedOriginal D p → ∀ h : Nonempty (singleForkAppendsChoice D p),
    SlopeComparison A (Classical.choice h).val 0 1 none
  pair : ∀ p q, orderedOriginals D p q → ∀ h : Nonempty (protectedAppendsChoice D p q),
    SlopeComparison A (Classical.choice h).val 0 1 (some (q,2,3))

def ScheduledEndpointRankDataStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ h : Nonempty (realizedChoices D), ScheduledEndpointRankData (Classical.choice h).val

def EndpointChangeStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
      ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
        |activeCubic D tag p q 1 false - activeCubic D tag p q 1 true| ≤ C / (D.N : ℝ)

private def probeTest (D : Trial) {k : ℕ} (i j : Fin k) : SourceTest D k :=
  fun σ => sourceProbeFeature D 0 (σ i) * sourceProbeFeature D 0 (σ j)

private theorem abs_probeTest (D : Trial) {k : ℕ} (i j : Fin k) (σ : Fin k → SourceSpin D) :
    |probeTest D i j σ| = 1 := by
  simp [probeTest, sourceProbeFeature, abs_mul]

private def probeFactor (D : Trial) {k : ℕ} (H : HistoryTree k) (i j : Fin k) : Factor D :=
  ⟨k,H,probeTest D i j,fun _ => 1,fun _ => 1⟩

private def protectedProbeFactor {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Level) (i j a b : Fin k) : Factor D :=
  { protectedFactor H q a b with scalar := probeTest D i j }

private theorem probeFactor_bound (D : Trial) {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    FactorBound 32 (probeFactor D H i j) := by
  refine ⟨Fin.pos i, (fun σ => (abs_probeTest D i j σ).le.trans (by norm_num)), ?_, ?_, ?_⟩
  · intro σ
    change |(1:ℝ)| ≤ 32
    norm_num
  · intro σ
    change |(1:ℝ)| ≤ 32
    norm_num
  · intro σ
    change |(1:ℝ) - 1| ≤ _
    rw [sub_self,abs_zero]
    positivity

private theorem protectedProbeFactor_bound {D : Trial} (hN : 2 ≤ D.N) {k : ℕ}
    (H : HistoryTree k) (q : Level) (i j a b : Fin k) :
    FactorBound 32 (protectedProbeFactor (D := D) H q i j a b) := by
  have h := (protectedFactor_bound hN H q a b).mono (show (2:ℝ) ≤ 32 by norm_num)
  exact ⟨Fin.pos i, (fun σ => (abs_probeTest D i j σ).le.trans (by norm_num)), h.2.2⟩

private theorem abs_activeRowPrefactor (D : Trial) (tag : MarkedTest) :
    |activeRowPrefactor D tag| ≤ 1 := by
  cases tag
  · norm_num [activeRowPrefactor]
  · have hp : (0:ℝ) < D.N := by exact_mod_cast D.positiveSize
    have hN : (1:ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    exact (abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN) hp.le)) ▸
      (div_le_one hp).mpr (by linarith)

private theorem abs_activeCubic_sub_of_parts {D : Trial} {tag : MarkedTest} {p q : Level}
    {J S : ℝ} (hJ : 0 ≤ J)
    (pure : |activeSplitCorner D tag p q [0,0,0] 1 false -
        activeSplitCorner D tag p q [0,0,0] 1 true| ≤ 2*J / (D.N : ℝ))
    (mixed : |activeSplitCorner D tag p q [0,1,1] 1 false -
        activeSplitCorner D tag p q [0,1,1] 1 true| ≤ 2*J / (D.N : ℝ))
    (slope : |quadraticRestorationSlope D tag p q 1 false -
        quadraticRestorationSlope D tag p q 1 true| ≤ S / (D.N : ℝ)) :
    |activeCubic D tag p q 1 false - activeCubic D tag p q 1 true| ≤ (1 + 2*J + S) / (D.N : ℝ) := by
  let a := activeSplitCorner D tag p q [0,0,0] 1 false - activeSplitCorner D tag p q [0,0,0] 1 true
  let b := activeSplitCorner D tag p q [0,1,1] 1 false - activeSplitCorner D tag p q [0,1,1] 1 true
  let c := quadraticRestorationSlope D tag p q 1 false - quadraticRestorationSlope D tag p q 1 true
  let n := (D.N : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast D.positiveSize
  have point : |a / 6 - b / 2| ≤ 2*J/n := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ)),
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have hp : |a| / 6 ≤ (2*J/n) / 6 := div_le_div_of_nonneg_right pure (by norm_num)
    have hm : |b| / 2 ≤ (2*J/n) / 2 := div_le_div_of_nonneg_right mixed (by norm_num)
    have hJn : 0 ≤ 2*J/n := by positivity
    linarith only [hp,hm,hJn]
  have hm : |activeRowPrefactor D tag * (a/6-b/2)| ≤ 2*J/n := by
    rw [abs_mul]
    exact (mul_le_mul (abs_activeRowPrefactor D tag) point (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul _)
  rw [show activeCubic D tag p q 1 false - activeCubic D tag p q 1 true =
    activeRowPrefactor D tag * (a/6-b/2) - c by unfold activeCubic a b c; ring]
  refine ((abs_sub _ _).trans (add_le_add hm slope)).trans ?_
  simp only [add_div]
  have : 0 ≤ 1/n := by positivity
  linarith

theorem endpointChange_of_scheduledRankData
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    (rankData : ScheduledEndpointRankDataStatement) : EndpointChangeStatement := by
  intro β hβ
  let J := jetBudget β 18 3 32
  let S := slopeBudget β
  have hJ : 0 ≤ J := jetBudget_nonneg _ _ _ (by norm_num)
  have hS : 0 ≤ S := by
    have h := jetBudget_nonneg β 18 1 (B := 32) (by norm_num)
    dsimp [S,slopeBudget]
    positivity
  refine ⟨1 + 2*J + S, by linarith, ?_⟩
  intro D K trial hβD dom tag p q originals
  have hterminal := terminal_not_supported contact slope dom
  have trivialBound : (0 : ℝ) ≤ (1 + 2*J + S) / (D.N : ℝ) := by positivity
  by_cases h : Nonempty (realizedChoices D)
  · let a := Classical.choice h
    have data := rankData D K trial dom h
    have hJ' : jetBudget D.β 18 3 32 = J := by simp [J,hβD]
    have hS' : slopeBudget D.β = S := by simp [S,hβD]
    have compare (moves : List (Fin 2)) (fs : List (Factor D)) (len : moves.length = 3)
        (bounds : ∀ F ∈ fs, FactorBound 32 F)
        (histories : ∀ F ∈ fs, SupportedHistory D F.history)
        (size : (fs.map Factor.arity).sum + 2 * moves.length ≤ 18) :
        |splitSourceJet a.val 1 false moves (fs.map (Factor.read false)) -
          splitSourceJet a.val 1 true moves (fs.map (Factor.read true))| ≤ J / (D.N : ℝ) := by
      have hc := abs_splitSourceJet_sub_le dom hterminal a.val a.property
        (data.split moves fs (by omega)) (supportedMeets_of_supportedHistories hterminal a.property histories)
        .root 18 (by norm_num) bounds size
      simpa only [len,hJ'] using hc
    cases tag with
    | oneOriginal =>
      by_cases hC : Nonempty (singleForkAppendsChoice D p)
      · let P := Classical.choice hC
        let C := P.val
        have hH := single_supportedHistory originals P
        have corner (moves : List (Fin 2)) (len : moves.length = 3) :
            |activeSplitCorner D .oneOriginal p q moves 1 false -
              activeSplitCorner D .oneOriginal p q moves 1 true| ≤ 2*J / (D.N : ℝ) := by
          let f := probeFactor D C.base 0 1
          have hc := compare moves [f] len (by simpa [f] using probeFactor_bound D C.base 0 1)
            (by simpa [f,probeFactor] using hH) (by simp [f,probeFactor,len])
          have eq (full : Bool) : activeSplitCorner D .oneOriginal p q moves 1 full =
              splitSourceJet a.val 1 full moves ([f].map (Factor.read full)) := by
            simp only [activeSplitCorner,chooseSourceValue,dite_eq_left h,dite_eq_left hC]
            cases full <;> rfl
          rw [eq false,eq true]
          exact hc.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        obtain ⟨E,hbase,sections,agree⟩ := data.one p originals hC
        have hE : SupportedHistory D E.base := hbase.symm ▸ hH
        have hs := abs_slopeCoefficient_sub dom hterminal a.property
          (fun fs => data.split [1] fs (by decide)) (by decide : (2:ℕ) ≤ 4)
          E hE 0 1 none false sections
        rw [← agree false,← agree true] at hs
        have eq (full : Bool) : quadraticRestorationSlope D .oneOriginal p q 1 full =
            sourcePrefactor D false * C.integral (slopePayoff a.val C 0 1 none full) := by
          simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left h,dite_eq_left hC]
          cases full <;> rfl
        rw [← eq false,← eq true,hS'] at hs
        exact abs_activeCubic_sub_of_parts hJ (corner _ rfl) (corner _ rfl) hs
      · simpa only [activeCubic,activeSplitCorner,quadraticRestorationSlope,chooseSourceValue,
          dite_eq_left h,dite_eq_right hC,zero_div,sub_zero,mul_zero,abs_zero] using trivialBound
    | protectedPair =>
      by_cases hC : Nonempty (protectedAppendsChoice D p q)
      · let P := Classical.choice hC
        let C := P.val
        have hH := protected_supportedHistory originals P
        have corner (moves : List (Fin 2)) (len : moves.length = 3) :
            |activeSplitCorner D .protectedPair p q moves 1 false -
              activeSplitCorner D .protectedPair p q moves 1 true| ≤ 2*J / (D.N : ℝ) := by
          let f := protectedProbeFactor (D := D) C.base q 0 1 2 3
          let g := probeFactor D C.base 0 1
          let b := protectedFactor (D := D) C.base q 2 3
          have hb := (protectedFactor_bound dom.2.1 C.base q 2 3).mono (show (2:ℝ) ≤ 32 by norm_num)
          have hf := protectedProbeFactor_bound dom.2.1 C.base q 0 1 2 3
          have one := compare moves [f] len (by simpa [f] using hf)
            (by simpa [f,protectedProbeFactor,protectedFactor] using hH)
            (by simp [f,protectedProbeFactor,protectedFactor,len])
          have two := compare moves [g,b] len (by
            simp [g,b,probeFactor_bound,hb])
            (by simpa [g,b,probeFactor,protectedFactor] using And.intro hH hH)
            (by simp [g,b,probeFactor,protectedFactor,len])
          have eq (full : Bool) : activeSplitCorner D .protectedPair p q moves 1 full =
              splitSourceJet a.val 1 full moves ([f].map (Factor.read full)) -
                splitSourceJet a.val 1 full moves ([g,b].map (Factor.read full)) := by
            simp only [activeSplitCorner,chooseSourceValue,dite_eq_left h,dite_eq_left hC]
            cases full <;> rfl
          rw [eq false,eq true,sub_sub_sub_comm]
          exact ((abs_sub _ _).trans (add_le_add one two)).trans_eq (by ring)
        obtain ⟨E,hbase,sections,agree⟩ := data.pair p q originals hC
        have hE : SupportedHistory D E.base := hbase.symm ▸ hH
        have hs := abs_slopeCoefficient_sub dom hterminal a.property
          (fun fs => data.split [1] fs (by decide)) (by decide : (4:ℕ) ≤ 4)
          E hE 0 1 (some (q,2,3)) true sections
        rw [← agree false,← agree true] at hs
        have eq (full : Bool) : quadraticRestorationSlope D .protectedPair p q 1 full =
            sourcePrefactor D true * C.integral (slopePayoff a.val C 0 1 (some (q,2,3)) full) := by
          simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left h,dite_eq_left hC]
          cases full <;> rfl
        rw [← eq false,← eq true,hS'] at hs
        exact abs_activeCubic_sub_of_parts hJ (corner _ rfl) (corner _ rfl) hs
      · simpa only [activeCubic,activeSplitCorner,quadraticRestorationSlope,chooseSourceValue,
          dite_eq_left h,dite_eq_right hC,zero_div,sub_zero,mul_zero,abs_zero] using trivialBound
  · simpa only [activeCubic,activeSplitCorner,quadraticRestorationSlope,chooseSourceValue,
      dite_eq_right h,zero_div,sub_zero,mul_zero,abs_zero] using trivialBound

theorem endpointChange_of_rankData
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    (rankData : EndpointRankDataStatement) : EndpointChangeStatement := by
  apply endpointChange_of_scheduledRankData contact slope
  intro D K trial dom h
  have d := rankData D K trial dom h
  exact ⟨d.split,fun p hp hC => ⟨(Classical.choice hC).val,rfl,d.one p hp hC,fun _ => rfl⟩,
    fun p q hpq hC => ⟨(Classical.choice hC).val,rfl,d.pair p q hpq hC,fun _ => rfl⟩⟩

end SKUpper.Route.CubicSite
