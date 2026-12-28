module
public import SKUpper.Route.Marked.CubicReachableAxis
public import SKUpper.Route.Marked.CubicLegalRankSections

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace SKUpper.Route.MarkedHeat

theorem mixedCubicReach_uniformBound {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (start : List (SplitRawTreeTest D))
    {L : ℕ} {B : ℝ} (hB : 1 ≤ B) (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ X ∈ start, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B)
    (moves : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (xs : List (SplitRawTreeTest D)), MixedCubicReach A start moves xs →
      ∀ t : ℝ, |splitSourceJet A t false moves xs| ≤ M := by
  let capacity := L + 6
  have length_le (xs : List (SplitRawTreeTest D)) (pos : ∀ X ∈ xs, 0 < X.arity) :
      xs.length ≤ (xs.map SplitRawTreeTest.arity).sum := by
    induction xs with
    | nil => simp
    | cons X xs ih =>
      have hp := pos X (by simp)
      have ht := ih (fun Y hy => pos Y (by simp [hy]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have facts {xs depth} (reachable : MixedCubicReach A start depth xs) :
      xs.length ≤ capacity ∧ ∀ X ∈ xs, (0 < X.arity ∧ X.arity ≤ capacity) ∧
        (∀ σ, |X.scalarTest σ| ≤ B*8) ∧ ∀ σ, |X.restTest σ| ≤ B*8 := by
    obtain ⟨_,hs,ht⟩ := mixedCubicReach_bounds reachable hB size tests
    have cap : (xs.map SplitRawTreeTest.arity).sum ≤ capacity := by dsimp [capacity]; omega
    refine ⟨(length_le xs (fun X hX => (ht X hX).1)).trans cap, ?_⟩
    intro X hX
    have hx := ht X hX
    have hsize : X.arity ≤ (xs.map SplitRawTreeTest.arity).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨X,hX,rfl⟩)
    have hpow : (2:ℝ)^(3-depth.length) ≤ 8 := by
      calc
        _ ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        _ = _ := by norm_num
    have hc := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hB)
    exact ⟨⟨hx.1,hsize.trans cap⟩,fun σ => (hx.2.1 σ).trans hc,fun σ => (hx.2.2 σ).trans hc⟩
  induction moves with
  | nil =>
    have hC : 1 ≤ B*8 := by linarith
    have hQ := one_le_mul_of_one_le_of_one_le hC hC
    refine ⟨(B*8*(B*8))^capacity, pow_nonneg (zero_le_one.trans hQ) _, ?_⟩
    intro xs hx t
    obtain ⟨hl,ht⟩ := facts hx
    exact (abs_split_terminal_product dom A t false xs hC (fun X hX => (ht X hX).2)).trans
      (pow_le_pow_right₀ hQ hl)
  | cons c moves ih =>
    obtain ⟨M,hM,hPay⟩ := ih
    let Q := (4*(capacity:ℝ)^2+2*capacity+1)*M
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    refine ⟨|incidentVariance D / 2| * (capacity * Q), by positivity, ?_⟩
    intro xs hx t
    obtain ⟨hl,ht⟩ := facts hx
    have hd := abs_splitSourceProduct_of_occurrences A c false xs (splitSourceJet A t false moves)
      capacity hM (fun X hX => (ht X hX).1)
      (fun pre X post eq u => hPay _ (.ofWithin (eq ▸ hx) u) t)
      (fun pre X post eq w => hPay _ (.ofIndependent (eq ▸ hx) w) t)
    rw [splitSourceJet,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hQ)

theorem mixedCubicRankSections_of_legalCharts {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (start : List (SplitRawTreeTest D))
    {L : ℕ} {B : ℝ} (hB : 1 ≤ B) (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ X ∈ start, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B)
    (charts : ∀ c moves pre (X : SplitRawTreeTest D) post,
      MixedCubicReach A start (c::moves) (pre ++ X::post) → ∀ t ∈ Icc (0:ℝ) 1,
      let receive := fun ys => splitSourceJet A t false moves (pre ++ ys ++ post)
      let S := A X.arity X.history
      (∃ g, FusionUnitMoveMeasurableV5 (D := D) X.history g ∧
        ∀ u, ReservedMoveLegalV4 D X.history u → g u = receive [X.insert (u.apply S) c false]) ∧
      AEStronglyMeasurable (fun w => receive [X,splitIndependentRawTest D (S.independent w) c false])
        (freeRanks D.s)) :
    MixedCubicRankSections A start := by
  intro c moves pre X post hx t ht
  obtain ⟨⟨g,hg,hagree⟩,hi⟩ := charts c moves pre X post hx t ht
  obtain ⟨M,hM,hpay⟩ := mixedCubicReach_uniformBound dom A start hB size tests moves
  have hpos := (mixedCubicReach_bounds hx hB size tests).2.2 X (by simp)
  apply splitRankIntegrable_of_legalCharts X (A X.arity X.history) c false _ hpos.1 g hg hagree hi hM
  · intro u
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hpay _ (.ofWithin hx u) t
  · intro w
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hpay _ (.ofIndependent hx w) t

end SKUpper.Route.MarkedHeat
