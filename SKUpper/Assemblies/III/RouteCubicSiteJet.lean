module
public import SKUpper.Assemblies.III.RouteCubicSiteFactors
public import SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
import all SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped Classical
namespace SKUpper.Route.CubicSite

open private SKUpper.Route.withinMoveAE_paid_supported from
  SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
open private PairedSiteWithinMoveAEV6.mono from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def PaidWithin (D : Trial) {k : ℕ} (H : HistoryTree k) (u : WithinMove H.vertices k) : Prop :=
  u.coefficient D H.skeleton ≠ 0 ∧ ∀ r ∈ u.creationRanks, freeQuantile D r ∈ freeSupport D

inductive Reach {D : Trial} (A : SourceChoices D) (colors : List (Fin 2))
    (start : List (Factor D)) : List (Fin 2) → List (Factor D) → Prop
  | root : Reach A colors start colors start
  | within {c moves pre X post} (h : Reach A colors start (c :: moves) (pre ++ X :: post))
      (u : WithinMove X.history.vertices X.arity) (pay : PaidWithin D X.history u) :
      Reach A colors start moves (pre ++ X.insert (u.apply (A X.arity X.history)) c :: post)
  | independent {c moves pre X post} (h : Reach A colors start (c :: moves) (pre ++ X :: post))
      (w : ℝ) (hw : w ∈ Ioo 0 (1 - D.s)) :
      Reach A colors start moves
        (pre ++ X :: independentFactor ((A X.arity X.history).independent w) c :: post)

def RankSections {D : Trial} (A : SourceChoices D) (colors : List (Fin 2))
    (start : List (Factor D)) : Prop :=
  ∀ (c : Fin 2) moves pre (X : Factor D) post,
    Reach A colors start (c :: moves) (pre ++ X :: post) → ∀ full,
    RankedSourceIntegrable D X.history.skeleton
      (activeSplitTestsV3 (X.read full) (A X.arity X.history) c full (fun ys =>
        splitSourceJet A 1 full moves (pre.map (Factor.read full) ++ ys ++ post.map (Factor.read full))))

def SupportedMeets {D : Trial} (A : SourceChoices D) (colors : List (Fin 2))
    (start : List (Factor D)) : Prop :=
  ∀ (c : Fin 2) moves pre (X : Factor D) post,
    Reach A colors start (c :: moves) (pre ++ X :: post) →
    ∀ u : WithinMove X.history.vertices X.arity, PaidWithin D X.history u →
    let U := u.apply (A X.arity X.history)
    pairMeet U.after.original (U.first,U.second) = 0 ∨
      pairMeet U.after.original (U.first,U.second) ∈ freeSupport D

private theorem abs_splitSourceProduct_sub_le {D : Trial} (A : SourceChoices D)
    (c : Fin 2) (xs : List (Factor D)) (receive : Bool → List (SplitRawTreeTest D) → ℝ)
    (L : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (size : ∀ X ∈ xs, 0 < X.arity ∧ X.arity ≤ L)
    (sections : ∀ pre X post, xs = pre ++ X :: post → ∀ full,
      RankedSourceIntegrable D X.history.skeleton
        (activeSplitTestsV3 (X.read full) (A X.arity X.history) c full (fun ys =>
          receive full (pre.map (Factor.read full) ++ ys ++ post.map (Factor.read full)))))
    (within : ∀ pre X post, xs = pre ++ X :: post →
      PairedSiteWithinMoveAEV6 D X.history (fun u =>
        let ns := pre ++ X.insert (u.apply (A X.arity X.history)) c :: post
        |receive false (ns.map (Factor.read false)) - receive true (ns.map (Factor.read true))| ≤ M))
    (independent : ∀ pre X post, xs = pre ++ X :: post → ∀ᵐ w ∂freeRanks D.s,
      let ns := pre ++ X :: independentFactor ((A X.arity X.history).independent w) c :: post
      |receive false (ns.map (Factor.read false)) - receive true (ns.map (Factor.read true))| ≤ M) :
    |splitSourceProduct A c false (receive false) (xs.map (Factor.read false)) -
      splitSourceProduct A c true (receive true) (xs.map (Factor.read true))| ≤
      xs.length * ((4 * (L : ℝ)^2 + 2 * L + 2) * M) := by
  induction xs generalizing receive with
  | nil => simp [splitSourceProduct]
  | cons X xs ih =>
    obtain ⟨hk,hL⟩ := size X (by simp)
    have head := abs_splitEvaluationFor_sub_le X.history (A X.arity X.history) c X.scalar X.rest X.full
      (fun ys => receive false (ys ++ xs.map (Factor.read false)))
      (fun ys => receive true (ys ++ xs.map (Factor.read true))) hk hM
      (by simpa only [List.map_nil,List.nil_append] using sections [] X xs rfl false)
      (by simpa only [List.map_nil,List.nil_append] using sections [] X xs rfl true)
      (by
        refine (within [] X xs rfl).mono fun u hu => ?_
        let U := u.apply (A X.arity X.history)
        change |receive false ((X.read false).insert U c false :: xs.map (Factor.read false)) -
          receive true ((X.read true).insert U c true :: xs.map (Factor.read true))| ≤ M
        rw [← Factor.read_insert false, ← Factor.read_insert true]
        exact hu)
      (by
        filter_upwards [independent [] X xs rfl] with w hw
        let H := (A X.arity X.history).independent w
        change |receive false (X.read false :: splitIndependentRawTest D H c false :: xs.map (Factor.read false)) -
          receive true (X.read true :: splitIndependentRawTest D H c true :: xs.map (Factor.read true))| ≤ M
        rw [← independentFactor_read false, ← independentFactor_read true]
        exact hw)
    have head' : _ ≤ (4 * (L : ℝ)^2 + 2 * L + 2) * M := head.trans (mul_le_mul_of_nonneg_right
      (by
        have h : (X.arity : ℝ) ≤ L := by exact_mod_cast hL
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) X.arity) h 2
        linarith only [h,hs]) hM)
    have tail := ih (fun full ys => receive full (X.read full :: ys)) (fun Y hy => size Y (by simp [hy]))
      (fun pre Y post eq full => sections (X::pre) Y post (congrArg (List.cons X) eq) full)
      (fun pre Y post eq => within (X::pre) Y post (congrArg (List.cons X) eq))
      (fun pre Y post eq => independent (X::pre) Y post (congrArg (List.cons X) eq))
    simp only [List.map_cons,splitSourceProduct,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add head' tail).trans_eq ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

private theorem abs_terminal_product_sub_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (xs : List (Factor D)) {B : ℝ} (hB : 1 ≤ B)
    (tests : ∀ X ∈ xs, FactorBound B X) :
    (∀ full, |(xs.map (fun X => (X.read full).value 1)).prod| ≤ (2 * B * B)^xs.length) ∧
    |(xs.map (fun X => (X.read false).value 1)).prod -
      (xs.map (fun X => (X.read true).value 1)).prod| ≤
      (2 * B * B)^xs.length / (D.N : ℝ) := by
  have hp : 0 ≤ 2 * B * B := by positivity
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have x := (tests X (by simp)).read_value dom
    obtain ⟨ht,hδ⟩ := ih (fun Y hy => tests Y (by simp [hy]))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    refine ⟨fun full => ?_, ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul (x.1 full) (ht full) (abs_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (pow_nonneg hp _))
    · let r := (xs.map (fun Y => (Y.read false).value 1)).prod
      let s := (xs.map (fun Y => (Y.read true).value 1)).prod
      let a := (X.read false).value 1
      let b := (X.read true).value 1
      change |a*r-b*s| ≤ _
      rw [show a*r-b*s = (a-b)*r + b*(r-s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul x.2 (ht false) (abs_nonneg _) (by positivity))
        (mul_le_mul (x.1 true) hδ (abs_nonneg _) (by positivity))).trans_eq (by ring)

def jetBudget (β : ℝ) (L : ℕ) : ℕ → ℝ → ℝ
  | 0, B => (2 * B * B)^L
  | n+1, B => β^2 / 2 * (L * ((4 * (L : ℝ)^2 + 2 * L + 2) * jetBudget β L n (4*B)))

private theorem jetBudget_nonneg (β : ℝ) (L n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ jetBudget β L n B := by
  induction n generalizing B with
  | zero => simp only [jetBudget]; positivity
  | succ n ih =>
    simp only [jetBudget]
    have := ih (B := 4 * B) (by positivity)
    positivity

theorem incidentVariance_le_beta_sq (D : Trial) : incidentVariance D ≤ D.β^2 := by
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have h : ((D.N : ℝ) - 1) / D.N ≤ 1 := (div_le_one hN).2 (by linarith)
  calc
    _ = D.β^2 * oldTime D * (((D.N : ℝ) - 1) / D.N) := by unfold incidentVariance; ring
    _ ≤ D.β^2 * oldTime D := mul_le_of_le_one_right (by positivity) h
    _ ≤ D.β^2 := mul_le_of_le_one_right (sq_nonneg _) (oldTimeBound D)

private theorem arity_of_mem {D : Trial} {X : Factor D} {xs : List (Factor D)} (hX : X ∈ xs) :
    X.arity ≤ (xs.map Factor.arity).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨X,hX,rfl⟩)

private theorem length_le_arity {D : Trial} (xs : List (Factor D))
    (hpos : ∀ X ∈ xs, 0 < X.arity) : xs.length ≤ (xs.map Factor.arity).sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have h := ih (fun Y hy => hpos Y (by simp [hy]))
    have hp := hpos X (by simp)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem independent_meet_supported {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (g : CanonicalAppendGeometry S) {w : ℝ}
    (hw : w ∈ Ioo 0 (1-D.s)) : pairMeet (S.independent w).original (0,1) ∈ freeSupport D := by
  let J := S.independent w
  obtain ⟨_,_,hmeet,_⟩ := g.2.2.2.2.2 w hw
  have eq : pairMeet J.original (0,1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans hmeet
  rw [eq]
  exact parisiFreeQuantile_mem_support D.profile.val D.s
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ ⟨hw.1,hw.2.le⟩

theorem abs_splitSourceJet_sub_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hterminal : (1 : Level) ∉ freeSupport D)
    (A : SourceChoices D) (realized : RealizedSourceChoices D A)
    {colors : List (Fin 2)} {start : List (Factor D)}
    (sections : RankSections A colors start) (support : SupportedMeets A colors start)
    {moves : List (Fin 2)} {xs : List (Factor D)} (reach : Reach A colors start moves xs)
    (L : ℕ) {B : ℝ} (hB : 1 ≤ B) (tests : ∀ X ∈ xs, FactorBound B X)
    (size : (xs.map Factor.arity).sum + 2*moves.length ≤ L) :
    |splitSourceJet A 1 false moves (xs.map (Factor.read false)) -
      splitSourceJet A 1 true moves (xs.map (Factor.read true))| ≤
      jetBudget D.β L moves.length B / (D.N : ℝ) := by
  induction moves generalizing xs B with
  | nil =>
    have hlen := (length_le_arity xs (fun X hX => (tests X hX).1)).trans (by simpa using size)
    simp only [splitSourceJet,List.map_map,Function.comp_def,List.length_nil,jetBudget]
    apply (abs_terminal_product_sub_le dom xs hB tests).2.trans
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by nlinarith) hlen) (Nat.cast_nonneg _)
  | cons c moves ih =>
    let M := jetBudget D.β L moves.length (4*B) / (D.N : ℝ)
    have hM : 0 ≤ M := div_nonneg (jetBudget_nonneg _ _ _ (by positivity)) (Nat.cast_nonneg _)
    have hs : (xs.map Factor.arity).sum ≤ L := by omega
    have hlen := (length_le_arity xs (fun X hX => (tests X hX).1)).trans hs
    have weaken : B ≤ 4 * B := by linarith
    have hBound := abs_splitSourceProduct_sub_le A c xs (fun full => splitSourceJet A 1 full moves)
      L hM (fun X hX => ⟨(tests X hX).1,(arity_of_mem hX).trans hs⟩)
      (fun pre X post eq => sections c moves pre X post (eq ▸ reach)) ?_ ?_
    · rw [splitSourceJet,splitSourceJet,← mul_sub,abs_mul,
        abs_of_nonneg (div_nonneg (Marked.incidentVariance_nonneg D) (by norm_num))]
      calc
        _ ≤ incidentVariance D / 2 * ((xs.length : ℝ) * ((4 * (L : ℝ)^2 + 2 * L + 2) * M)) :=
          mul_le_mul_of_nonneg_left hBound (div_nonneg (Marked.incidentVariance_nonneg D) (by norm_num))
        _ ≤ D.β^2 / 2 * (L * ((4 * (L : ℝ)^2 + 2 * L + 2) * M)) := by
          apply mul_le_mul (by linarith only [incidentVariance_le_beta_sq D]) _
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hM)) (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
        _ = _ := by simp only [List.length_cons,jetBudget,M]; ring
    · intro pre X post eq
      have hX := tests X (eq ▸ (by simp : X ∈ pre ++ X :: post))
      apply (withinMoveAE_paid_supported X.history hX.1).mono
      intro u hu
      let U := u.apply (A X.arity X.history)
      have hU := hX.insert dom.2.1 hterminal U (by linarith) c (support c moves pre X post (eq ▸ reach) u hu)
      apply ih (.within (eq ▸ reach) u hu) (by linarith) _ _
      · intro Y hY
        simp only [List.mem_append,List.mem_cons] at hY
        rcases hY with hY | rfl | hY
        · exact (tests Y (eq ▸ List.mem_append_left _ hY)).mono weaken
        · exact hU
        · exact (tests Y (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hY))).mono weaken
      · have hUsize := (Marked.addressedAppend_arity_bounds U).2
        rw [eq] at size
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons] at size ⊢
        change _ + (U.arity + _) + _ ≤ _
        omega
    · intro pre X post eq
      have hX := tests X (eq ▸ (by simp : X ∈ pre ++ X :: post))
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
      let H := (A X.arity X.history).independent w
      have hI := independentFactor_bound dom.2.1 hterminal H c
        (Or.inr (independent_meet_supported (realized _ _ hX.1).1 hw))
      apply ih (.independent (eq ▸ reach) w hw) (by linarith) _ _
      · intro Y hY
        simp only [List.mem_append,List.mem_cons] at hY
        rcases hY with hY | rfl | rfl | hY
        · exact (tests Y (eq ▸ List.mem_append_left _ hY)).mono weaken
        · exact hX.mono weaken
        · exact hI.mono (by linarith)
        · exact (tests Y (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hY))).mono weaken
      · rw [eq] at size
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons] at size ⊢
        change _ + (X.arity + (2 + _)) + _ ≤ _
        omega

end SKUpper.Route.CubicSite
