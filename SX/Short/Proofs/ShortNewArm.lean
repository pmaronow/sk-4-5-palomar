module
public import SX.Short.Statements.Mixed
import UActualClock
import SpineExterior
import ShortMixedNamedPrice
import ShortMixedJointFork
import EnergyDrawThermalLaw
import UQScalarSingleton
import KLinearEarlierOdd

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper Paper FRSB QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity Thermal
open scoped Classical Topology ENNReal NNReal

noncomputable section
set_option maxHeartbeats 250000

private theorem class_added {h : ℕ} (t : JointTimes h) (v : Level) :
    shortClass t v = .added ↔ v = t.2 := by
  unfold shortClass
  split_ifs <;> simp_all

private theorem gate_miss {O : Type} (q : Level) (i j : ℕ) (U : CompactTree (Name O))
    (h : U.sharedLevel (mark j false) (mark j true) ≠ q) :
    clockGateProduct (hardClockGate q) (mixedSplitGates i j) U = 0 := by
  have hh : clockGateFactor (hardClockGate q) (pairClockGate j true) U = 0 := by
    by_cases hs : U.shareLeaf (mark j false) (mark j true) <;>
      simp [clockGateFactor, pairClockGate, hardClockGate, h, hs]
  change clockGateFactor (hardClockGate q) (pairClockGate i false) U *
    (clockGateFactor (hardClockGate q) (pairClockGate j true) U * 1) = 0
  rw [hh, zero_mul, mul_zero]

private theorem gate_at {O : Type} (q : Level) (i j : ℕ) (U : CompactTree (Name O))
    (h : U.sharedLevel (mark i false) (mark i true) = q) (hq : q < 1)
    (hn : U.labels.Nodup) :
    clockGateProduct (hardClockGate q) (mixedSplitGates i j) U = 0 := by
  have hs : ¬ U.shareLeaf (mark i false) (mark i true) := fun he =>
    (ne_of_lt hq) (h.symm.trans (U.sharedLevel_eq_one_of_share _ _ hn he))
  have hh : clockGateFactor (hardClockGate q) (pairClockGate i false) U = 0 := by
    simp [clockGateFactor, pairClockGate, hardClockGate, h, hs]
  change clockGateFactor (hardClockGate q) (pairClockGate i false) U *
    (clockGateFactor (hardClockGate q) (pairClockGate j true) U * 1) = 0
  rw [hh, zero_mul]

private theorem earlier_names {h : ℕ} (u : Fin h → Level) :
    ((jointPast u).flatMap fun z => [z.2.1, z.2.2]).Nodup := by
  unfold jointPast
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [Function.onFun, List.getElem_ofFn, List.disjoint_left, List.mem_cons,
      List.not_mem_nil, or_false]
    intro z hz hz'
    rcases hz with rfl | rfl <;> simp_all [Fin.ext_iff, Nat.ne_of_lt hab]

private theorem original_added_zero {s : ShortScope} {n h : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ) (hij : i ≠ j) (hp : t.2 < 1) :
    shortResidual f t G i j false .added = 0 := by
  classical
  let e := jointInclusion (JointName h)
  let a := e (none, false)
  let b := e (none, true)
  let B := renameObservations (renameObserved e) (jointPast t.1)
  let T := combTree (.inl a) (.inl b) t.2 B
  let l := marks (O := JointName h ⊕ Bool) i ++ marks j
  have hN : ((↑l : Multiset (Name (JointName h ⊕ Bool))) + T.labels).Nodup := by
    dsimp only [T]
    rw [comb_labels, Multiset.nodup_add, Multiset.nodup_add]
    have hB : B.flatMap (fun z => [z.2.1, z.2.2]) =
        ((jointPast t.1).flatMap (fun z => [z.2.1, z.2.2])).map (renameObserved e) := by
      simp [B, renameObservations, List.flatMap_map, List.map_flatMap]
    rw [hB]
    simp only [Multiset.coe_nodup, List.nodup_map_iff (renameObserved_injective e.injective)]
    refine ⟨by simp [l, marks, mark, hij], ⟨earlier_names t.1, ?_, ?_⟩, ?_⟩
    · simp [a, b, e, jointInclusion]
    · simp [Multiset.disjoint_left, jointPast, List.mem_flatMap, List.mem_ofFn, a, b, e,
        jointInclusion, renameObserved]
    · simp [Multiset.disjoint_left, l, marks, mark, jointPast, List.mem_flatMap, List.mem_ofFn,
        a, b, e, jointInclusion, renameObserved]
  simp only [shortResidual, shortReplacement, Bool.false_eq_true, ite_false]
  change T.run (.ofFree x.D.s (freeMeasure x.D)) 0 l _ = 0
  trans T.run (.ofFree x.D.s (freeMeasure x.D)) 0 l (fun _ => 0)
  · apply T.run_labels
    intro U hU
    by_cases hu : shortClass t (U.sharedLevel (mark i false) (mark i true)) = .added
    · simp only [ite_eq_left hu]
      have hv := (class_added t _).mp hu
      rw [gate_at t.2 i j U hv hp (hU.symm ▸ hN), zero_mul]
    · simp only [ite_eq_right hu]
  · simpa only [zero_mul] using run_mul (.ofFree x.D.s (freeMeasure x.D)) 0 l T 0 (fun _ => 1)

private theorem choose_cut_labels {X : Type} (w : CompactWeights) (x : X) (p : Level)
    (P : CompactForest X) (F G : CompactTree X → ℝ)
    (he : ∀ Q, forestLabels Q = x ::ₘ forestLabels P → F (.fork p Q) = G (.fork p Q)) :
    (.fork p P : CompactTree X).choose w x p F = (.fork p P : CompactTree X).choose w x p G := by
  simp only [Spine.choose_at]
  rw [CompactTree.chooseForest_congr_on_labels w x p P _ _ he, he]
  simp [forestLabels, twig, CompactTree.labels]

private theorem run_cut_labels {X : Type} (w : CompactWeights) (p : Level)
    (P : CompactForest X) (xs : List X) (F G : CompactTree X → ℝ)
    (he : ∀ Q, forestLabels Q = (↑xs : Multiset X) + forestLabels P →
      F (.fork p Q) = G (.fork p Q)) :
    (.fork p P : CompactTree X).run w p xs F = (.fork p P : CompactTree X).run w p xs G := by
  induction xs generalizing P with
  | nil => exact he P (by simp)
  | cons x xs ih =>
    simp only [CompactTree.run]
    apply choose_cut_labels
    intro Q hQ
    apply ih
    intro R hR
    apply he
    rw [hR, hQ]
    exact (Multiset.add_cons ..).trans (Multiset.cons_add ..).symm

private theorem onEdge_excludes {X : Type} (S : Spine X) (x : X) {q z : Level}
    (hS : S.excludesClock q) (hz : q ≠ z) : (S.onEdge x z).excludesClock q := by
  induction S with
  | hole => exact ⟨hz, by simp [forestForkNodes], trivial, by simp [forestForkNodes, twig, forkNodes]⟩
  | fork p L S R ih => exact ⟨hS.1, hS.2.1, ih hS.2.2.1, hS.2.2.2⟩

private theorem exterior_zero {X : Type} (w : CompactWeights) (x : X) (a : Level)
    {p r : Level} (hpr : p < r) (hp : w.free {p} = 0) (hr : w.free {r} = 0)
    (S : Spine X) (hS : S.excludesClock p) (hR : S.excludesClock r) (F : Spine X → ℝ)
    (hF : ∀ U, U.excludesClock p → U.excludesClock r → F U = 0) :
    S.exterior w x a p F = 0 := by
  have hOutside : S.outside w x a F = 0 := by
    calc
      _ = S.outside w x a (fun U => if U.excludesClock p then F U else 0) :=
        S.outside_congr_noClock w p hp x a hS _ _ (fun U h => (ite_eq_left h).symm)
      _ = S.outside w x a (fun _ => 0) := by
        apply S.outside_congr_noClock w r hr x a hR
        intro U h
        split_ifs with h'
        · exact hF U h' h
        · rfl
      _ = 0 := S.outside_zero w x a
  rw [Spine.exterior, hOutside]
  suffices h : (∫ z in Ioo (S.cut a) p, F (S.onEdge x z) ∂w.free) = 0 by rw [h, sub_zero]
  rw [← integral_zero (G := ℝ) (μ := w.free.restrict (Ioo (S.cut a) p))]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz =>
    hF _ (onEdge_excludes S x hS (ne_of_gt hz.2)) (onEdge_excludes S x hR (ne_of_gt (hz.2.trans hpr)))

private theorem localize_run {X : Type} (w : CompactWeights) (a : Level) {p r : Level}
    (hpr : p < r) (hp : w.free {p} = 0) (hr : w.free {r} = 0)
    (S : Spine X) (hS : S.excludesClock p) (hR : S.excludesClock r)
    (P : CompactForest X) (xs required : List X) (hxs : xs.Nodup)
    (hsub : xs ⊆ required) (hnew : ∀ x ∈ xs, x ∉ forestLabels P)
    (F : CompactTree X → ℝ)
    (hF : ∀ (U : Spine X) (Q : CompactForest X), U.excludesClock p → U.excludesClock r →
      (∃ x ∈ required, x ∉ forestLabels Q) → F (U.plug (.fork p Q)) = 0) :
    (S.plug (.fork p P)).run w a xs F =
      (.fork p P : CompactTree X).run w p xs (fun U => F (S.plug U)) := by
  induction xs generalizing S P with
  | nil => rfl
  | cons x xs ih =>
    simp only [CompactTree.run]
    rw [S.splitAtFork w x a p P]
    have hn := List.nodup_cons.mp hxs
    have hsub' : xs ⊆ required := fun y hy => hsub (List.mem_cons_of_mem _ hy)
    have hnew' : ∀ y ∈ xs, y ∉ forestLabels P := fun y hy => hnew y (List.mem_cons_of_mem _ hy)
    have hOut : S.exterior w x a p (fun U => (U.plug (.fork p P)).run w a xs F) = 0 := by
      apply exterior_zero w x a hpr hp hr S hS hR
      intro U hU hUr
      rw [ih U hU hUr P hn.2 hsub' hnew']
      trans (.fork p P : CompactTree X).run w p xs (fun _ => 0)
      · apply run_cut_labels
        intro Q hQ
        apply hF U Q hU hUr
        refine ⟨x, hsub List.mem_cons_self, ?_⟩
        rw [hQ, Multiset.mem_add, Multiset.mem_coe]
        exact not_or.mpr ⟨hn.1, hnew x List.mem_cons_self⟩
      · simpa only [zero_mul] using run_mul w p xs (.fork p P) 0 (fun _ => 1)
    rw [hOut, add_zero]
    apply choose_cut_labels
    intro Q hQ
    apply ih S hS hR Q hn.2 hsub'
    intro y hy
    rw [hQ, Multiset.mem_cons]
    exact not_or.mpr ⟨fun e => hn.1 (e ▸ hy), hnew' y hy⟩

private def scalarLip (E : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * E ^ k

private theorem scalarLip_mono {E : ℝ≥0} (hE : 1 ≤ E) {m n : ℕ} (h : m ≤ n) :
    scalarLip E m ≤ scalarLip E n :=
  mul_le_mul' (Nat.cast_le.mpr h) (pow_le_pow_right₀ hE h)

private theorem scalarLip_add {E : ℝ≥0} (hE : 1 ≤ E) (m n : ℕ) :
    scalarLip E m + scalarLip E n ≤ scalarLip E (m+n) := by
  unfold scalarLip
  rw [Nat.cast_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (Nat.le_add_right m n)) (zero_le : 0 ≤ (m:ℝ≥0)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (Nat.le_add_left n m)) (zero_le : 0 ≤ (n:ℝ≥0)))

private theorem transition_parity (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a q : Level) {F : ℝ → ℝ} (hm : Measurable F) {c : ℝ}
    (hF : ∀ x, F (-x) = c * F x) (x : ℝ) :
    compactTransition β μ a q F (-x) = c * compactTransition β μ a q F x := by
  unfold compactTransition
  rw [scalarTransition_reflection β hβ μ a _ _ hm]
  simp only [scalarTransitionExpectation, hF, integral_const_mul]

mutual
  private theorem scalar_tree_reg (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp (β^2)).toNNReal ≤ E)
      (a : Level) {X : Type} (T : CompactTree X) :
      LipschitzWith (scalarLip E T.size) (scalarTreeValue β μ a T) ∧
        (∀ x, scalarTreeValue β μ a T (-x) = (-1:ℝ)^T.labels.card * scalarTreeValue β μ a T x) := by
    cases T with
    | leaf A =>
      have hL : 1 ≤ scalarLip E 1 := by simpa [scalarLip] using hE
      by_cases h : A.card % 2 = 0
      · constructor
        · simpa [scalarTreeValue, CompactTree.size, h] using (LipschitzWith.const' (1:ℝ)).weaken
            (show (0:ℝ≥0) ≤ scalarLip E 1 from zero_le)
        · simp [scalarTreeValue, CompactTree.labels, h, neg_one_pow_eq_pow_mod_two (R := ℝ) A.card]
      · have hc : A.card % 2 = 1 := by omega
        constructor
        · simpa [scalarTreeValue, CompactTree.size, h, Scalar.scalarMagnetization] using
            (lipschitzWith_parisiGradient_all β μ a).weaken hL
        · simp [scalarTreeValue, CompactTree.labels, Scalar.scalarMagnetization,
            neg_one_pow_eq_pow_mod_two (R := ℝ) A.card, hc, parisiGradient_odd β hβ μ (a:ℝ) _ a.property]
    | fork q P =>
      obtain ⟨hl, hpar⟩ := scalar_forest_reg β hβ μ E hE he (max a q) P
      have hb := (scalarForestValue_control β μ P (max a q)).2
      constructor
      · change LipschitzWith (scalarLip E (1+P.size))
          (scalarTransitionExpectation β μ a (max a q) (le_max_left _ _)
            (scalarForestValue β μ (max a q) P))
        refine (scalarTransition_lipschitz β hβ μ a _ (le_max_left _ _) hl hb).weaken ?_
        calc
          _ ≤ scalarLip E P.size * E := mul_le_mul_of_nonneg_left he zero_le
          _ = (P.size : ℝ≥0) * E^(1+P.size) := by rw [scalarLip, mul_assoc, Nat.add_comm 1 P.size, pow_succ]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left P.size 1) zero_le
      · exact transition_parity β hβ μ a q hl.continuous.measurable hpar
  termination_by structural T

  private theorem scalar_forest_reg (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp (β^2)).toNNReal ≤ E)
      (a : Level) {X : Type} (P : CompactForest X) :
      LipschitzWith (scalarLip E P.size) (scalarForestValue β μ a P) ∧
        (∀ x, scalarForestValue β μ a P (-x) =
          (-1:ℝ)^(forestLabels P).card * scalarForestValue β μ a P x) := by
    cases P with
    | nil =>
      simp only [scalarForestValue, CompactForest.size, scalarLip, Nat.cast_zero, zero_mul,
        forestLabels, Multiset.card_zero, pow_zero, one_mul, forall_const, and_true]
      exact LipschitzWith.const' _
    | cons T P =>
      obtain ⟨hlT, hpT⟩ := scalar_tree_reg β hβ μ E hE he a T
      obtain ⟨hlP, hpP⟩ := scalar_forest_reg β hβ μ E hE he a P
      have h := lipschitz_product_of_bounds (A := 1) (B := 1) hlT hlP
        (fun x => by simpa using (scalarTreeValue_control β μ T a).2 x)
        (fun x => by simpa using (scalarForestValue_control β μ P a).2 x)
      constructor
      · apply h.weaken
        simpa only [mul_one, one_mul, CompactForest.size] using scalarLip_add hE T.size P.size
      · intro x
        simp only [scalarForestValue, hpT, hpP, forestLabels, Multiset.card_add, pow_add]
        ring
  termination_by structural P
end

mutual
  private theorem selected_tree_size {X : Type} (k : X → Bool) (T : CompactTree X) :
      (selectTreeMarks k T).size = T.size := by
    cases T with
    | leaf => rfl
    | fork q P => simp only [selectTreeMarks, CompactTree.size, selected_size k P]
  termination_by structural T

  private theorem selected_size {X : Type} (k : X → Bool) (P : CompactForest X) :
      (selectForestMarks k P).size = P.size := by
    cases P with
    | nil => rfl
    | cons T P => simp only [selectForestMarks, CompactForest.size, selected_tree_size k T, selected_size k P]
  termination_by structural P
end

private theorem selected_single_gain {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp (β^2)).toNNReal ≤ E)
    (q : Level) (keep : X → Bool) (L R : CompactForest X) (C : CompactTree X)
    (hs : (C.labels.filter (fun z => keep z = true)).card = 1)
    (ho : Odd (((forestLabels (L.append R)).filter (fun z => keep z = true)).card)) :
    |scalarSelected β μ keep (.fork q (L.append (.cons C R)))| ≤
      scalarLip E ((L.append R).size) * SKSharp.Thermal.scalarFieldSquareConstant β * (q:ℝ) := by
  let F := maskedScalarForest β μ q keep (L.append R)
  obtain ⟨hl, hp⟩ := scalar_forest_reg β hβ μ E hE he q (selectForestMarks keep (L.append R))
  rw [selected_size] at hl
  have hF : Function.Odd F := by
    intro y
    have hh := hp y
    rw [UpperFlank.selectForestMarks_labels, ho.neg_one_pow, neg_one_mul] at hh
    exact hh
  let H := fun y => Scalar.scalarMagnetization β μ q y * F y
  have hb (y : ℝ) : ‖H y‖ ≤ 1 := by
    dsimp only [H]
    rw [norm_mul, ← one_mul (1:ℝ)]
    exact mul_le_mul (norm_parisiGradient_le_one β μ _) (norm_maskedScalarForest_le_one β μ q keep _ y)
      (norm_nonneg _) zero_le_one
  have hm : Measurable H := (lipschitzWith_parisiGradient_all β μ q).continuous.measurable.mul hl.continuous.measurable
  have hqt : (0:Level) ≤ q := q.property.1
  have hval : scalarSelected β μ keep (.fork q (L.append (.cons C R))) = compactTransition β μ 0 q H 0 := by
    unfold scalarSelected
    change compactTransition β μ 0 q (maskedScalarForest β μ (max 0 q) keep (L.append (.cons C R))) 0 = _
    rw [max_eq_right hqt]
    congr 1
    funext y
    rw [maskedScalarForest_append]
    change maskedScalarForest β μ q keep L y *
      (maskedScalarTree β μ q keep C y * maskedScalarForest β μ q keep R y) = H y
    rw [UpperFlank.maskedScalarTree_single β hβ μ q C keep hs]
    dsimp only [H,F]
    rw [maskedScalarForest_append]
    ring
  rw [hval, scalarTransition_root_expectation β hβ μ q hm hb]
  simp_rw [← SKSharp.Thermal.scalarField_eq_optimalStateReal β hβ μ q]
  simpa only [NNReal.coe_one, one_mul, H, Scalar.scalarMagnetization] using
    scalarEarlier_twoOdd_price β hβ μ q
      (parisiGradient_odd β hβ μ q · q.property) hF (lipschitzWith_parisiGradient_all β μ q) hl

private theorem fork_count {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) {x : X} (hx : x ∈ forestLabels P) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  rw [Spine.plug_labels] at hn
  exact Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp hn).2.1 hx

private theorem residual_product_price {X : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine X) (hS : S.sideOrdered) (p : Level) (P : CompactForest X)
    (hP : P.forward p) (z t : X)
    (hzt : separatedAtFork z t P)
    (hz : (forestShapeLabels (forestShapeOf P).1).count z = 1)
    (ht' : (forestShapeLabels (forestShapeOf P).1).count t = 1)
    (H : Spine.SideOutcome D.N S → ℝ) :
    let M := trialCompleted D ht
    let μ := D.profile.val
    let V (ω : AnisotropicDisorderBrownianSample D.N) :=
      nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
    (∫ ω, S.prefixRead D ht (fun σ => |H σ|) ω * V ω ∂anisotropicMeasureSampleLaw M μ D.s) ≤
      √(∫ ω, (∫ y, (H y)^2 ∂S.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D) *
        √(physicalThermalSquare D p) := by
  intro M μ V
  let ν := S.forkLaw M μ D.s p P
  let _ : IsProbabilityMeasure ν := S.forkLaw_probability M μ D.s p P
  let _ := S.trialSideKernel_markov D
  let Z (ζ : Spine.ForkSample D.N S P) := forkResidual D ht p P z t (ζ.1, ζ.2.2)
  have hZm : Measurable Z := (forkResidual_measurable D ht p P z t).comp
    (measurable_fst.prodMk measurable_snd.snd)
  have hZtop : MemLp Z ⊤ ν := MemLp.of_bound hZm.aestronglyMeasurable 4
    (.of_forall fun v => forkResidual_bound D ht p P z t (v.1, v.2.2))
  have hZ : MemLp Z 2 ν := hZtop.mono_exponent le_top
  have hZsq : (∫ ζ, (Z ζ)^2 ∂ν) = physicalThermalSquare D p := by
    have hh := S.forkResidual_square_path D ht hS p P hP z t hzt hz ht' (fun _ => 1)
    have hOne (ω : Path.Point D) : (∫ _ : Spine.SideOutcome D.N S, (1:ℝ) ∂S.trialSideKernel D ω) = 1 := by
      change (∫ _ : Spine.SideOutcome D.N S, (1:ℝ) ∂S.trialSideKernel D (ω : Sample D)) = 1
      let _ : IsProbabilityMeasure (S.trialSideKernel D (ω : Sample D)) :=
        IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) (ω : Sample D)
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hOne, one_mul, Energy.drawThermal_integral_eq] at hh
    simpa only [ν, Z, one_mul] using hh
  have hX := S.forkResidual_abs_product D ht hS p P hP z t hzt hz ht' (fun v => |H v|) Z hZ
  change |∫ ζ, (|H ζ.2.1| * Z ζ) * Z ζ ∂ν| ≤ _ at hX
  rw [hZsq] at hX
  simp only [sq_abs] at hX
  have hE := S.forkResidual_square D ht p P hP z t hzt hz ht' (fun v => |H v|)
  rw [← hE]
  refine (le_abs_self _).trans ?_
  simpa only [pow_two, mul_assoc, Z, ν] using hX

private theorem named_fork_focus {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    (k : X) (hn : (S.plug (.fork p P)).labels.Nodup) (hk : k ∈ forestLabels P) :
    ∃ (L R : CompactForest X) (J : Spine X) (A : Multiset X),
      P = L.append (.cons (J.plug (.leaf A)) R) ∧
      (S.plug (.fork p P)).focus k = some ⟨S.attach (.fork p L J R), A⟩ := by
  have hn' : (.fork p P : CompactTree X).labels.Nodup :=
    (Multiset.nodup_add.mp (by simpa only [Spine.plug_labels] using hn)).2.1
  obtain ⟨⟨Q, A⟩, _, hq, hk', _⟩ := (.fork p P : CompactTree X).focus_of_nodup k hn' hk
  dsimp only at hq hk'
  cases Q with
  | hole => cases hq
  | fork q L J R =>
    obtain ⟨rfl, rfl⟩ := CompactTree.fork.inj hq
    refine ⟨L, R, J, A, rfl, ?_⟩
    rw [show S.plug (.fork p (L.append (.cons (J.plug (.leaf A)) R))) =
      (S.attach (.fork p L J R)).plug (.leaf A) by rw [Spine.attach_plug]; rfl]
    exact Spine.focus_plug _ _ _ hk' (Spine.omitsOutside_of_plug_nodup _ (.leaf A) (by
      rwa [Spine.attach_plug]) hk')

mutual
  private theorem forward_ordered {X : Type} {a : Level} (T : CompactTree X)
      (h : T.forward a) : Deletion.Ordered a T := by
    cases T with
    | leaf => trivial
    | fork q P => exact ⟨h.1, forward_forest_ordered P h.2⟩
  termination_by structural T

  private theorem forward_forest_ordered {X : Type} {a : Level} (P : CompactForest X)
      (h : P.forward a) : Deletion.OrderedForest a P := by
    cases P with
    | nil => trivial
    | cons T P => exact ⟨forward_ordered T h.1, forward_forest_ordered P h.2⟩
  termination_by structural P
end

private theorem fork_projected_read {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (hS : S.ordered 0) (p : Level) (hc : S.cut 0 ≤ p)
    (P : CompactForest (Name O)) (hP : P.forward p)
    (a : O) (ha : Sum.inl a ∈ forestLabels P) (i : ℕ)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hR : ∀ o ∈ R, Sum.inl o ∈ S.labels)
    (M : Finset (Name O)) (hRM : ∀ o ∈ R, Sum.inl o ∈ M)
    (hiM : ∀ b, mark i b ∈ M) (hiP : ∀ b, mark i b ∈ forestLabels P)
    (hsep : separatedAtFork (mark i false) (mark i true) P)
    (hs : ¬(S.plug (.fork p P)).shareLeaf (mark i false) (mark i true))
    (hl : (S.plug (.fork p P)).sharedLevel (mark i false) (mark i true) = p)
    (hn : (S.plug (.fork p P)).labels.Nodup)
    (hM : ∀ x ∈ M, x ∈ (S.plug (.fork p P)).labels)
    (hf : (S.plug (.fork p P)).forward 0) :
    mixedProjectedMoment D ht G p a i M (S.plug (.fork p P)) =
      ∫ ω, S.prefixRead D ht (fun v => G (fun o => S.readSide v (.inl o))) ω *
        (anchorPredictor D ht p ω)^2 ∂anisotropicMeasureSampleLaw (trialCompleted D ht) D.profile.val D.s := by
  let T := S.plug (.fork p P)
  let D' := trialCompleted D ht
  let μ := D.profile.val
  let H (v : Spine.SideOutcome D.N S) := G (fun o => S.readSide v (.inl o))
  let F := forkPairTest D p (forestShapeOf P).1 (mark i false) (mark i true)
  let W := anchorPredictor D ht p
  have hN (x : Name O) (hx : x ∈ M) : @Multiset.count _ (Classical.decEq _) x T.labels = 1 :=
    @Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hn (hM x hx)
  obtain ⟨L, R', J, A, eP, hFocus⟩ := named_fork_focus S p P (.inl a) hn ha
  have hJ : J.ordered p := by
    have h := forward_forest_ordered P hP
    rw [eP] at h
    have hj : Deletion.Ordered p (J.plug (.leaf A)) := by
      clear * - h
      induction L using CompactForest.rec (motive_1 := fun _ => True) with
      | leaf => trivial
      | fork => trivial
      | nil => exact h.1
      | cons U us _ ih => exact ih h.2
    have h' := (J.ordered_plug_split p (.leaf A) hj).1
    clear * - h'
    induction J generalizing p with
    | hole => trivial
    | fork q L J R ih => exact ⟨h'.1, ih q h'.2⟩
  have hW : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] W :=
    (nativePairRead_measurable D ht p _).comp (adapted_anisotropicNativeObservation D' μ p)
  unfold mixedProjectedMoment
  rw [clippedAnchorNamed_eq _ _ _ _ T hf _ _ W hn (S.mem_plug _ ha)]
  rw [CompactTree.anchoredNamed, hFocus, Option.elim_some]
  have hLaw := S.anchoredNamed_forkLaw D' μ D.s J p L R' A hS hc hJ M
    (mixedProjectedTest D G i M T) W hW (anchorPredictor_bound D ht p) (by simpa only [← eP] using hN)
  rw [← eP] at hLaw
  rw [hLaw]
  calc
    _ = ∫ v, W v.1 * (H v.2.1 * F v.2.2) ∂S.forkLaw D' μ D.s p P := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      apply congrArg (W v.1 * ·)
      let a' := readNames M (S.continuationShape (.fork p P)) (S.readFork p P v)
      have hExt : G (old (readAssignment a')) = H v.2.1 :=
        hG _ _ fun o ho => S.readFork_side p P M _ (hRM o ho) (hR o ho) (hN _ (hRM o ho)) v
      have hAct (b : Bool) : readAssignment a' (mark i b) = Spine.readForkChild P v.2.2 (mark i b) :=
        S.readFork_active p P M _ (hiM b) (hiP b) (hN _ (hiM b)) v
      change G (old (readAssignment a')) * markedFluctuation D i T (readAssignment a') = _
      rw [hExt]
      simp only [markedFluctuation, T, hs, hl, ite_false, atPair, hAct]
      rfl
    _ = _ := by
      rw [S.forkLaw_weighted_factor D' μ D.s p P H F W (anchorPredictor_measurable D ht p)
        (anchorPredictor_bound D ht p)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      dsimp only [F]
      rw [forkPairTest_integral D ht p _ _ hP _ _
        ((separatesPair_iff_realize _ _ _ _).mpr (by rwa [realize_forestShapeOf]))
        (fork_count S p P hn (hiP false)) (fork_count S p P hn (hiP true))]
      unfold W Spine.prefixRead anchorPredictor
      ring

private theorem fork_augmented_read {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (hS : S.ordered 0) (p : Level) (hc : S.cut 0 ≤ p)
    (P : CompactForest (Name O)) (c d : O) (i : ℕ)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hR : ∀ o ∈ R, Sum.inl o ∈ S.labels)
    (hcP : Sum.inl c ∈ forestLabels P) (hdP : Sum.inl d ∈ forestLabels P)
    (hiP : ∀ b, mark i b ∈ forestLabels P)
    (hs : ¬(S.plug (.fork p P)).shareLeaf (mark i false) (mark i true))
    (hl : (S.plug (.fork p P)).sharedLevel (mark i false) (mark i true) = p)
    (hn : (S.plug (.fork p P)).labels.Nodup)
    (hf : (S.plug (.fork p P)).forward 0) :
    clippedProductMoment D ht D.profile.val (augmentedMixedTest D G p c d) {i} (S.plug (.fork p P)) =
      ∫ v, G (fun o => S.readSide v.2.1 (.inl o)) *
        (forkPairTest D p (forestShapeOf P).1 (.inl c) (.inl d) v.2.2 *
          forkPairTest D p (forestShapeOf P).1 (mark i false) (mark i true) v.2.2)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  let T := S.plug (.fork p P)
  let M : Finset (Name O) := ⟨T.labels, hn⟩
  let F (a : Assignment (Configuration D.N) M) := G (old (readAssignment a)) *
    (centeredDrawOverlap D p (readAssignment a (.inl c), readAssignment a (.inl d)) *
      centeredDrawOverlap D p (readAssignment a (mark i false), readAssignment a (mark i true)))
  have hN (x : Name O) (hx : x ∈ M) : @Multiset.count _ (Classical.decEq _) x T.labels = 1 :=
    @Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hn hx
  have hmS (x : Name O) (h : x ∈ S.labels) : x ∈ M := by
    change x ∈ T.labels
    dsimp only [T]
    rw [Spine.plug_labels]
    exact Multiset.mem_add.mpr (.inl h)
  have hmP (x : Name O) (h : x ∈ forestLabels P) : x ∈ M :=
    S.mem_plug (.fork p P) h
  rw [clippedProductMoment_eq D ht _ _ T hf]
  trans ∫ v, F (readNames M (shapeOf T).1 v) ∂spinLaw (trialCompleted D ht) D.profile.val D.s
      (shapeOf T).1 (shapeOf T).2
  · unfold productMoment CompactTree.namedEval
    apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    let w := readName (shapeOf T).1 v
    let a := readNames M (shapeOf T).1 v
    have he : G (old (readAssignment a)) = G (old w) :=
      hG _ _ fun o ho => read_mem a (hmS _ (hR o ho))
    change augmentedMixedTest D G p c d (old w) *
      (∏ j ∈ ({i} : Labels), markedFluctuation D j T w) = F a
    rw [Finset.prod_singleton]
    dsimp only [F]
    rw [he, read_mem a (hmP _ hcP), read_mem a (hmP _ hdP),
      read_mem a (hmP _ (hiP false)), read_mem a (hmP _ (hiP true))]
    simp only [augmentedMixedTest, old, markedFluctuation, T, hs, hl, ite_false, atPair,
      centeredDrawOverlap]
    ring
  · rw [S.namedFork_integral (trialCompleted D ht) D.profile.val D.s hS hc P M F hN]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    let a := readNames M (S.continuationShape (.fork p P)) (S.readFork p P v)
    have he : G (old (readAssignment a)) = G (fun o => S.readSide v.2.1 (.inl o)) :=
      hG _ _ fun o ho => S.readFork_side p P M _ (hmS _ (hR o ho)) (hR o ho) (hN _ (hmS _ (hR o ho))) v
    have hAct (k : Name O) (hk : k ∈ forestLabels P) :
        readAssignment a k = Spine.readForkChild P v.2.2 k :=
      S.readFork_active p P M k (hmP _ hk) hk (hN _ (hmP _ hk)) v
    change F a = _
    simp only [F, he, hAct _ hcP, hAct _ hdP, hAct _ (hiP false), hAct _ (hiP true)]
    rfl

private theorem fork_physical_bound {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (hS : S.ordered 0) (hSo : S.sideOrdered)
    (p : Level) (hp : p < 1) (hc : S.cut 0 ≤ p)
    (P : CompactForest (Name O)) (hP : P.forward p)
    (a c d : O) (i : ℕ) (ha : Sum.inl a ∈ forestLabels P)
    (hcP : Sum.inl c ∈ forestLabels P) (hdP : Sum.inl d ∈ forestLabels P)
    (hiP : ∀ b, mark i b ∈ forestLabels P)
    (hcd : separatedAtFork (.inl c) (.inl d) P)
    (hsep : separatedAtFork (mark i false) (mark i true) P)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hR : ∀ o ∈ R, Sum.inl o ∈ S.labels)
    (M : Finset (Name O)) (hRM : ∀ o ∈ R, Sum.inl o ∈ M)
    (hiM : ∀ b, mark i b ∈ M)
    (hl : (S.plug (.fork p P)).sharedLevel (mark i false) (mark i true) = p)
    (hn : (S.plug (.fork p P)).labels.Nodup)
    (hM : ∀ x ∈ M, x ∈ (S.plug (.fork p P)).labels)
    (hf : (S.plug (.fork p P)).forward 0) :
    let T := S.plug (.fork p P)
    |clippedProductMoment D ht D.profile.val (augmentedMixedTest D G p c d) {i} T -
        mixedProjectedMoment D ht G p a i M T| ≤
      √(∫ ω, rawPrefixRead D S (fun v => (G v)^2) ω * Energy.drawThermal D p ω ∂Path.law D) *
        √(physicalThermalSquare D p) := by
  intro T
  have hs : ¬ T.shareLeaf (mark i false) (mark i true) := fun h =>
    (ne_of_lt hp) (hl.symm.trans (T.sharedLevel_eq_one_of_share _ _ hn h))
  rw [fork_augmented_read D ht S hS p hc P c d i G R hG hR hcP hdP hiP hs hl hn hf,
    fork_projected_read D ht S hS p hc P hP a ha i G R hG hR M hRM hiM hiP hsep hs hl hn hM hf]
  let H (v : Spine.SideOutcome D.N S) := G (fun o => S.readSide v (.inl o))
  have h := S.twiceRetained_prefix_price D ht H p P hP (.inl c) (.inl d) (mark i false) (mark i true) hcd hsep
    (fork_count S p P hn hcP) (fork_count S p P hn hdP)
    (fork_count S p P hn (hiP false)) (fork_count S p P hn (hiP true))
  exact h.trans (residual_product_price D ht S hSo p P hP (mark i false) (mark i true) hsep
    (fork_count S p P hn (hiP false)) (fork_count S p P hn (hiP true)) H)

private def combSideMap {X Y : Type} (N : ℕ) (e : X → Y) :
    (B : Observations X) → Spine.SideOutcome N (comb B) ≃ᵐ
      Spine.SideOutcome N (comb (renameObservations e B))
  | [] => MeasurableEquiv.refl Unit
  | (_, _, _) :: B =>
    (MeasurableEquiv.refl (Configuration N × (Configuration N × Unit))).prodCongr
      ((MeasurableEquiv.refl Unit).prodCongr (combSideMap N e B))

private theorem combSide_occurs {X Y : Type} {N : ℕ} (e : X → Y)
    (he : Function.Injective e) (B : Observations X) (x : X)
    (v : Configuration N) (z : Spine.SideOutcome N (comb B)) :
    occurs (e x) v (.fork (comb (renameObservations e B)).sideShape) (combSideMap N e B z) ↔
      occurs x v (.fork (comb B).sideShape) z := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    obtain ⟨q,c,d⟩ := a
    change (((e x ∈ ({e c} : Multiset Y) ∧ v = z.1.1) ∨
        ((e x ∈ ({e d} : Multiset Y) ∧ v = z.1.2.1) ∨ False)) ∨
        (False ∨ occurs (e x) v (.fork (comb (renameObservations e B)).sideShape)
          (combSideMap N e B z.2.2))) ↔
      (((x ∈ ({c} : Multiset X) ∧ v = z.1.1) ∨
        ((x ∈ ({d} : Multiset X) ∧ v = z.1.2.1) ∨ False)) ∨
        (False ∨ occurs x v (.fork (comb B).sideShape) z.2.2))
    simp only [Multiset.mem_singleton, he.eq_iff, ih]

private theorem combSide_read {X Y : Type} {N : ℕ} (e : X → Y)
    (he : Function.Injective e) (B : Observations X) (x : X)
    (z : Spine.SideOutcome N (comb B))
    (hc : ((comb B).labels).count x ≤ 1) :
    (comb (renameObservations e B)).readSide (combSideMap N e B z) (e x) =
      (comb B).readSide z x := by
  let T : CompactShape X := .fork (comb B).sideShape
  let U : CompactShape Y := .fork (comb (renameObservations e B)).sideShape
  have h : ∀ v, occurs (e x) v U (combSideMap N e B z) ↔ occurs x v T z :=
    fun v => combSide_occurs e he B x v z
  change readName U (combSideMap N e B z) (e x) = readName T z x
  have hCount : (shapeLabels T).count x ≤ 1 := by simpa only [T, shapeLabels, Spine.sideShape_labels] using hc
  by_cases hv : ∃ v, occurs x v T z
  · have hw : ∃ v, occurs (e x) v U (combSideMap N e B z) := hv.imp fun v => (h v).mpr
    unfold readName
    rw [dite_eq_left hv, dite_eq_left hw]
    exact occurs_unique x _ _ T z hCount ((h _).mp (Classical.choose_spec hw)) (Classical.choose_spec hv)
  · have hw : ¬∃ v, occurs (e x) v U (combSideMap N e B z) := fun hn => hv (hn.imp fun v => (h v).mp)
    unfold readName
    rw [dite_eq_right hv, dite_eq_right hw]

private theorem combSide_map {X Y : Type} (D : Trial) (e : X → Y) (B : Observations X)
    (ω : Sample D) :
    ((comb B).trialSideKernel D ω).map (combSideMap D.N e B) =
      (comb (renameObservations e B)).trialSideKernel D ω := by
  induction B with
  | nil => exact Measure.map_id
  | cons a B ih =>
    obtain ⟨q,c,d⟩ := a
    let P : CompactForest X := .cons (.twig c) (.cons (.twig d) .nil)
    let K : ProbabilityTheory.Kernel (Sample D) (Configuration D.N × (Configuration D.N × Unit)) :=
      trialPathForest D q (forestShapeOf P).1 (forestShapeOf P).2
    let J : ProbabilityTheory.Kernel (Sample D) Unit :=
      trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1
        (forestShapeOf (.nil : CompactForest X)).2
    let L := (comb B).trialSideKernel D
    let L' := (comb (renameObservations e B)).trialSideKernel D
    let _ : IsMarkovKernel K := trialPathForest_markov D q (forestShapeOf P).1 (forestShapeOf P).2
    let _ : IsMarkovKernel J := trialPathForest_markov D q (forestShapeOf (.nil : CompactForest X)).1
      (forestShapeOf (.nil : CompactForest X)).2
    let _ : IsMarkovKernel L := (comb B).trialSideKernel_markov D
    let _ : IsMarkovKernel L' := (comb (renameObservations e B)).trialSideKernel_markov D
    change ((K ×ₖ (J ×ₖ L)) ω).map (Prod.map id (Prod.map id (combSideMap D.N e B))) =
      (K ×ₖ (J ×ₖ L')) ω
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply,
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (combSideMap D.N e B).measurable),
      ← Measure.map_prod_map _ _ measurable_id (combSideMap D.N e B).measurable, Measure.map_id, Measure.map_id]
    rw [show (L ω).map (combSideMap D.N e B) = L' ω from ih]

private theorem comb_labels_side {X : Type} (B : Observations X) :
    (comb B).labels = (↑(B.flatMap (fun z => [z.2.1,z.2.2])) : Multiset X) := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    obtain ⟨q,c,d⟩ := a
    simp only [comb, Spine.labels, forestLabels, twig, CompactTree.labels, zero_add, add_zero, ih,
      List.flatMap_cons, List.cons_append, List.nil_append, ← Multiset.cons_coe, Multiset.cons_add]

private theorem side_average_rename (D : Trial) {h : ℕ} (t : JointTimes h)
    (G : JointTest h D.N) (ω : Path.Point D) :
    rawPrefixRead D (comb (renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast t.1)))
      (fun y => G (y ∘ jointInclusion (JointName h))) ω = jointSideAverage D t G ω := by
  let _ : DecidableEq (Name (JointName h)) := Classical.decEq _
  let e := renameObserved (jointInclusion (JointName h))
  let B := jointPast t.1
  let P := comb (renameObservations e B)
  let U := comb B
  have hn : U.labels.Nodup := by rw [comb_labels_side]; exact earlier_names t.1
  let E := combSideMap D.N e B
  let _ := forestOutcomeSingleton (S := Configuration D.N) P.sideShape
  let F (v : Spine.SideOutcome D.N P) := G (fun o => P.readSide v (e (.inl o)))
  change (∫ z, F z ∂P.trialSideKernel D ω) = _
  rw [← combSide_map D e B ω, integral_map E.measurable.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  change G (fun o => P.readSide (E v) (e (.inl o))) = G (fun o => U.readSide v (.inl o))
  apply congrArg G
  funext o
  exact combSide_read e (renameObserved_injective (jointInclusion (JointName h)).injective)
    B (.inl o) v (Multiset.nodup_iff_count_le_one.mp hn _)

private theorem sep_child {X : Type} {x y : X} (P : CompactForest X)
    (h : separatedAtFork x y P) {T : CompactTree X} (hT : T ∈ P.trees) :
    ¬(x ∈ T.labels ∧ y ∈ T.labels) := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons U V _ ih =>
    rcases List.mem_cons.mp hT with rfl | ht
    · exact h.1
    · exact ih h.2 ht

private theorem shared_child {X : Type} (P : CompactForest X) (hn : (forestLabels P).Nodup)
    {p r : Level} (hpr : p < r) (hr : r < 1) (x y : X)
    (h : (.fork p P : CompactTree X).sharedLevel x y = r) :
    ∃ T ∈ P.trees, x ∈ T.labels ∧ y ∈ T.labels ∧ r ∈ T.forkNodes := by
  have h' : ∃ T ∈ P.trees, x ∈ T.labels ∧ y ∈ T.labels := by
    by_contra! hc
    have hh := P.noSameChild_level p x y (fun T hT hxy => hc T hT hxy.1 hxy.2)
    exact (ne_of_lt hpr) (hh.symm.trans h)
  obtain ⟨T, hT, hx, hy⟩ := h'
  have he : T.sharedLevel x y = r := (P.sameChild_level hn p hT hx hy).symm.trans h
  exact ⟨T, hT, hx, hy, (T.sharedLevel_cases x y).elim (fun h => (ne_of_lt hr) (he.symm.trans h) |>.elim)
    (fun h => he ▸ h)⟩

private theorem child_window_member {X : Type} (P : CompactForest X) {T : CompactTree X}
    (hT : T ∈ P.trees) (q : Level) (h : q ∈ T.windowForks {q}) :
    q ∈ P.windowForks {q} := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons U V _ ih =>
    rcases List.mem_cons.mp hT with rfl | hT
    · exact Multiset.mem_add.mpr (.inl h)
    · exact Multiset.mem_add.mpr (.inr (ih hT))

private theorem unique_clock_child {X : Type} (P : CompactForest X) (q : Level)
    (hn : (P.windowForks {q}).Nodup) {T U : CompactTree X}
    (hT : T ∈ P.trees) (hU : U ∈ P.trees)
    (ht : q ∈ T.forkNodes) (hu : q ∈ U.forkNodes) : T = U := by
  have ht' := (T.mem_windowForks {q} q).mpr ⟨mem_singleton _,ht⟩
  have hu' := (U.mem_windowForks {q} q).mpr ⟨mem_singleton _,hu⟩
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons V P _ ih =>
    have hnd := Multiset.nodup_add.mp hn
    rcases List.mem_cons.mp hT with e | hT'
    · subst T
      rcases List.mem_cons.mp hU with e | hU'
      · exact e.symm
      · exact (Multiset.disjoint_left.mp hnd.2.2 ht' (child_window_member P hU' q hu')).elim
    · rcases List.mem_cons.mp hU with e | hU'
      · subst U
        exact (Multiset.disjoint_left.mp hnd.2.2 hu' (child_window_member P hT' q ht')).elim
      · exact ih hnd.2.1 hT' hU'

private theorem scalarCut_retime {X : Type} (φ : Level → Level) (hφ : Monotone φ)
    (S : Spine X) (a : Level) (hS : S.ordered a) :
    scalarSpineOrdered (φ a) (S.retimeClocks φ) ∧
      (S.retimeClocks φ).cut (φ a) = φ (S.cut a) := by
  induction S generalizing a with
  | hole => exact ⟨trivial, rfl⟩
  | fork q L S R ih =>
    obtain ⟨ho, he⟩ := ih q hS.2
    exact ⟨⟨hφ hS.1, ho⟩, he⟩

private theorem scalar_gain_cumulant {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (T : CompactTree X) (A B C : X → Bool) (K : ℝ)
    (h : ∀ u v : Bool, |scalarSelected β μ (fun z => ((u && A z) || B z) || (v && C z)) T| ≤ K) :
    |scalarThreeConnected β μ A B C T| ≤ 6*K := by
  let m (k : X → Bool) := scalarSelected β μ k T
  have hb (k : X → Bool) : |m k| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le (scalarSelected_bound _ _ _ _)
  have h₁ : |m A * m (fun z => B z || C z)| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (by simpa using h false true)
  have h₂ : |m B * m (fun z => A z || C z)| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (by simpa using h false false)
  have h₃ : |m (fun z => A z || B z) * m C| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (by simpa using h true false)
  have h₄ : |2*(m A*m B*m C)| ≤ 2*K := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hb _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hb _))).trans (by simpa using h false false)
  have h₀ : |m (fun z => (A z || B z) || C z)| ≤ K := by simpa using h true true
  unfold scalarThreeConnected
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add h₀ h₁)) h₂)) h₃)) h₄)).trans_eq (by ring)

private theorem card_filter_finset {X : Type} (M : Multiset X) (hn : M.Nodup)
    (K : Finset X) (hK : ∀ x ∈ K, x ∈ M) :
    (M.filter (· ∈ K)).card = K.card := by
  have e : M.filter (· ∈ K) = K.val :=
    (Multiset.Nodup.ext (hn.filter _) K.nodup).mpr fun x => by
      simp only [Multiset.mem_filter, Finset.mem_val]
      exact ⟨And.right, fun hx => ⟨hK x hx, hx⟩⟩
  rw [e]
  rfl

private theorem one_child_scalar_bound {X : Type} (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp (β^2)).toNNReal ≤ E)
    (p : Level) (P : CompactForest X) (hn : (forestLabels P).Nodup)
    (k : ℕ) (hk : P.size ≤ k) (A B C : Finset X)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hEvenA : Even A.card) (hEvenB : Even B.card) (hEvenC : Even C.card)
    (hM : ∀ x ∈ A ∪ B ∪ C, x ∈ forestLabels P)
    (U : CompactTree X) (hU : U ∈ P.trees) (z : X)
    (hz : z ∈ B) (hzU : z ∈ U.labels)
    (honly : ∀ x ∈ A ∪ B ∪ C, x ∈ U.labels → x = z) :
    |scalarThreeConnected β μ (fun x => decide (x ∈ A)) (fun x => decide (x ∈ B))
        (fun x => decide (x ∈ C)) (.fork p P)| ≤
      6*(scalarLip E k * SKSharp.Thermal.scalarFieldSquareConstant β * (p:ℝ)) := by
  apply scalar_gain_cumulant
  intro u v
  let A' := if u then A else ∅
  let C' := if v then C else ∅
  let J := A' ∪ B ∪ C'
  let test : X → Bool := fun x => ((u && decide (x ∈ A)) || decide (x ∈ B)) ||
    (v && decide (x ∈ C))
  have hJ (x : X) : test x = true ↔ x ∈ J := by cases u <;> cases v <;> simp [test,J,A',C',or_assoc]
  have hsub : J ⊆ A ∪ B ∪ C := by
    intro x hx
    cases u <;> cases v <;> simp_all only [J,A',C',Bool.false_eq_true,ite_false,ite_true,
      Finset.empty_union,Finset.union_empty,Finset.mem_union]
    all_goals tauto
  have hzJ : z ∈ J := Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  have hEven : Even J.card := by
    have h₁ : Disjoint A' B := by cases u <;> simp [A', hAB]
    have h₂ : Disjoint A' C' := by cases u <;> cases v <;> simp [A', C', hAC]
    have h₃ : Disjoint B C' := by cases v <;> simp [C', hBC]
    have h₄ : Even A'.card := by cases u <;> simp [A', hEvenA]
    have h₅ : Even C'.card := by cases v <;> simp [C', hEvenC]
    change Even ((A' ∪ B) ∪ C').card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h₂,h₃⟩),
      Finset.card_union_of_disjoint h₁]
    exact (h₄.add hEvenB).add h₅
  obtain ⟨L, R, rfl⟩ := P.locate_tree U hU
  have hN : U.labels.Nodup := by
    rw [Spine.append_labels, forestLabels, Multiset.nodup_add, Multiset.nodup_add] at hn
    exact hn.2.1.1
  have hOne : (U.labels.filter (fun x => test x = true)).card = 1 := by
    have e : (U.labels.filter (fun x => test x = true)) = {z} :=
      (Multiset.Nodup.ext (hN.filter _) (Multiset.nodup_singleton _)).mpr fun x => by
        rw [Multiset.mem_filter, Multiset.mem_singleton, hJ]
        refine ⟨fun h => honly x (hsub h.2) h.1, ?_⟩
        rintro rfl
        exact ⟨hzU,hzJ⟩
    rw [e, Multiset.card_singleton]
  have hTot : ((forestLabels (L.append (.cons U R))).filter (fun x => test x = true)).card = J.card := by
    simp_rw [hJ]
    exact card_filter_finset _ hn _ (fun x hx => hM x (hsub hx))
  have hSum : ((forestLabels (L.append R)).filter (fun x => test x = true)).card + 1 =
      J.card := by
    simp only [Spine.append_labels, forestLabels, Multiset.filter_add, Multiset.card_add] at hTot ⊢
    rw [hOne] at hTot
    omega
  have hOdd : Odd (((forestLabels (L.append R)).filter (fun x => test x = true)).card) := by
    obtain ⟨n,hn⟩ := hEven
    refine ⟨n-1, ?_⟩
    omega
  have hs := selected_single_gain β hβ μ E hE he p test L R U hOne hOdd
  have hsz : (L.append R).size ≤ k := by
    rw [size_append_forest, CompactForest.size] at hk
    rw [size_append_forest]
    omega
  exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (scalarLip_mono hE hsz)) (by
      unfold SKSharp.Thermal.scalarFieldSquareConstant
      positivity)) p.property.1)

private theorem retime_child {X : Type} (φ : Level → Level) (P : CompactForest X)
    {U : CompactTree X} (hU : U ∈ P.trees) :
    U.retimeClocks φ ∈ (P.retimeClocks φ).trees := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hU)
  | cons T P _ ih =>
    rcases List.mem_cons.mp hU with rfl | hU'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hU')

private theorem fork_scalar_bound {O : Type} (D : Trial) (clock : WeakClock D)
    (E : ℝ≥0) (hE : 1 ≤ E) (hExp : (Real.exp ((siteScalarBeta D)^2)).toNNReal ≤ E)
    (S : Spine (Name O)) (hSo : S.ordered 0)
    (p : Level) (hCut : S.cut 0 < p) (P : CompactForest (Name O))
    (k : ℕ) (hk : P.size ≤ k)
    (a b : O) (hab : a ≠ b) (i j : ℕ) (hij : i ≠ j)
    (T : CompactTree (Name O)) (hT : T ∈ P.trees)
    (ha : Sum.inl a ∈ T.labels) (hb : Sum.inl b ∈ T.labels)
    (hj : ∀ b, mark j b ∈ T.labels)
    (hi : ∀ b, mark i b ∈ forestLabels P)
    (hsep : separatedAtFork (mark i false) (mark i true) P)
    (hn : (S.plug (.fork p P)).labels.Nodup) (hf : (S.plug (.fork p P)).forward 0) :
    |projectedScalarFactor D a b i j (S.plug (.fork p P))| ≤
      6*(scalarLip E k * scalarFieldSquareConstant (siteScalarBeta D) * (varianceMap D p : ℝ)) := by
  let _ : DecidableEq (Name O) := Classical.decEq _
  let A : Finset (Name O) := {.inl a,.inl b}
  let B : Finset (Name O) := {mark i false,mark i true}
  let C : Finset (Name O) := {mark j false,mark j true}
  let β := siteScalarBeta D
  let μ := imageProfile D
  let φ := varianceMap D
  let P' := P.retimeClocks φ
  let S' := S.retimeClocks φ
  let U' : CompactTree (Name O) := .fork (φ p) P'
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hφ : StrictMono φ := clock.2.2.2.2.1
  have hφ0 : φ 0 = 0 := clock.2.2.2.2.2.1
  obtain ⟨hS', hCut'⟩ := scalarCut_retime φ hφ.monotone S 0 hSo
  rw [hφ0] at hS' hCut'
  have hBefore : Sites.Before (S'.cut 0) U' := by
    intro q cs h
    rw [← (CompactTree.fork.inj h).1, hCut']
    exact hφ hCut
  have hnParts := Multiset.nodup_add.mp (by rwa [← Spine.plug_labels] :
    (S.labels + (.fork p P : CompactTree (Name O)).labels).Nodup)
  have hnP : (forestLabels P).Nodup := hnParts.2.1
  have hInside : ∀ x ∈ A ∪ C, x ∈ T.labels := by
    intro x hx
    simp only [A, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · exact ha
    · exact hb
    · exact hj false
    · exact hj true
  have hAll : ∀ x ∈ A ∪ B ∪ C, x ∈ forestLabels P := by
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (hA | hB) | hC
    · exact (P.label_mem_trees x).mpr ⟨T, hT, hInside x (Finset.mem_union_left _ hA)⟩
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact hi false
      · exact hi true
    · exact (P.label_mem_trees x).mpr ⟨T, hT, hInside x (Finset.mem_union_right _ hC)⟩
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ B, z ∉ T.labels := by
    have hs := sep_child P hsep hT
    rcases not_and_or.mp hs with hn | hn
    · exact ⟨mark i false, by simp [B], hn⟩
    · exact ⟨mark i true, by simp [B], hn⟩
  obtain ⟨U, hU, hzU⟩ := (P.label_mem_trees z).mp
    (hAll z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
  have hUT : U ≠ T := fun e => hzT (e ▸ hzU)
  have hOnly : ∀ x ∈ A ∪ B ∪ C, x ∈ U.labels → x = z := by
    intro x hx hxU
    have hnI : x ∉ A ∪ C := fun h =>
      hUT (P.unique_label_child hnP hU hT hxU (hInside x h))
    have hxB : x ∈ B := by
      simp only [Finset.mem_union] at hx hnI
      tauto
    have hSplit := sep_child P hsep hU
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz hxB
    rcases hz with rfl | rfl <;> rcases hxB with rfl | rfl
    · rfl
    · exact (hSplit ⟨hzU,hxU⟩).elim
    · exact (hSplit ⟨hxU,hzU⟩).elim
    · rfl
  have hA : A.card = 2 := Finset.card_pair_eq_two_iff.mpr (Sum.inl_injective.ne hab)
  have hB : B.card = 2 := Finset.card_pair_eq_two_iff.mpr (mark_distinct i)
  have hC : C.card = 2 := Finset.card_pair_eq_two_iff.mpr (mark_distinct j)
  have hAB : Disjoint A B := by simp [A,B,Finset.disjoint_left,mark]
  have hAC : Disjoint A C := by simp [A,C,Finset.disjoint_left,mark]
  have hBC : Disjoint B C := by simp [B,C,Finset.disjoint_left,mark,hij]
  have hSmall := one_child_scalar_bound β hβ μ E hE hExp (φ p) P'
    (by simpa only [P', CompactForest.retime_labels] using hnP) k
    (by simpa only [P', CompactForest.retimeClocks_size] using hk) A B C hAB hAC hBC
    (hA.symm ▸ (by decide : Even (2:ℕ))) (hB.symm ▸ (by decide : Even (2:ℕ)))
    (hC.symm ▸ (by decide : Even (2:ℕ)))
    (by simpa only [P', CompactForest.retime_labels] using hAll)
    (U.retimeClocks φ) (retime_child φ P hU) z hz
    (by simpa only [CompactTree.retime_labels] using hzU)
    (by simpa only [CompactTree.retime_labels] using hOnly)
  have hOmit (K : Name O → Bool)
      (hK : ∀ x, K x = true → x ∈ A ∪ B ∪ C) :
      scalarSelected β μ K (S'.plug U') = scalarSelected β μ K U' := by
    unfold scalarSelected
    apply maskedScalarTree_spine_unselected β hβ μ 0 S' hS' K _ U' hBefore
    intro x hx
    by_contra! h
    have hOutside : x ∈ S.labels := by simpa only [S', Spine.retime_labels] using hx
    exact Multiset.disjoint_left.mp hnParts.2.2 hOutside (hAll x (hK x (Bool.eq_true_of_ne_false h)))
  let m₁ : Name O → Bool := keepPair (.inl a) (.inl b)
  let m₂ : Name O → Bool := keepPair (mark i false) (mark i true)
  let m₃ : Name O → Bool := keepPair (mark j false) (mark j true)
  have hmask (x : Name O) : (m₁ x = true → x ∈ A ∪ B ∪ C) ∧
      (m₂ x = true → x ∈ A ∪ B ∪ C) ∧ (m₃ x = true → x ∈ A ∪ B ∪ C) :=
    ⟨fun h => Finset.mem_union_left _ (Finset.mem_union_left _ ((keepPair_iff _ _ _).mp h)),
      fun h => Finset.mem_union_left _ (Finset.mem_union_right _ ((keepPair_iff _ _ _).mp h)),
      fun h => Finset.mem_union_right _ ((keepPair_iff _ _ _).mp h)⟩
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ _ _ hf, Spine.retime_plug]
  change |scalarThreeConnected β μ m₁ m₂ m₃ (S'.plug U')| ≤ _
  suffices e : scalarThreeConnected β μ m₁ m₂ m₃ (S'.plug U') =
      scalarThreeConnected β μ m₁ m₂ m₃ U' by rw [e]; exact hSmall
  unfold scalarThreeConnected
  rw [hOmit m₁ (fun x => (hmask x).1), hOmit m₂ (fun x => (hmask x).2.1),
    hOmit m₃ (fun x => (hmask x).2.2)]
  rw [hOmit (fun x => m₁ x || m₂ x) (fun x h => (Bool.or_eq_true_iff.mp h).elim (hmask x).1 (hmask x).2.1),
    hOmit (fun x => m₂ x || m₃ x) (fun x h => (Bool.or_eq_true_iff.mp h).elim (hmask x).2.1 (hmask x).2.2),
    hOmit (fun x => m₁ x || m₃ x) (fun x h => (Bool.or_eq_true_iff.mp h).elim (hmask x).1 (hmask x).2.2),
    hOmit (fun x => (m₁ x || m₂ x) || m₃ x) (fun x h => (Bool.or_eq_true_iff.mp h).elim
      (fun h => (Bool.or_eq_true_iff.mp h).elim (hmask x).1 (hmask x).2.1) (hmask x).2.2)]

private theorem comb_prefix {X : Type} (B : Observations X) (a p : Level)
    (hB : List.Pairwise (· ≤ ·) (a :: B.map Prod.fst))
    (hBefore : ∀ q ∈ B.map Prod.fst, q < p) (h : a < p) :
    (comb B).ordered a ∧ (comb B).sideOrdered ∧ (comb B).cut a < p ∧
      (∀ q, p ≤ q → (comb B).excludesClock q) ∧
      ∀ P : CompactForest X, P.forward p → ((comb B).plug (.fork p P)).forward a := by
  induction B generalizing a with
  | nil =>
    exact ⟨trivial,trivial,h,fun _ _ => trivial,fun _ hP => ⟨h.le,hP⟩⟩
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    have hb := List.pairwise_cons.mp hB
    have haq : a ≤ q := hb.1 q List.mem_cons_self
    have hqp := hBefore q List.mem_cons_self
    obtain ⟨ho,hs,hc,he,hf⟩ := ih q hb.2
      (fun v hv => hBefore v (List.mem_cons_of_mem _ hv)) hqp
    refine ⟨⟨haq,ho⟩,⟨?_,trivial,hs⟩,hc,?_,?_⟩
    · exact ⟨trivial,trivial,trivial⟩
    · intro r hr
      exact ⟨(ne_of_lt (hqp.trans_le hr)).symm, by simp [forestForkNodes, twig, forkNodes],
        he r hr, by simp [forestForkNodes]⟩
    · intro P hP
      exact ⟨haq,trivial,trivial,hf P hP,trivial⟩

private def addedForest {O : Type} (r : Level) (a b c d : O) : CompactForest (Name O) :=
  .cons (.twig (.inl c)) (.cons (.twig (.inl d)) (.cons (scalarPairTree (.inl a) (.inl b) r) .nil))

private def oldName {O : Type} : Name O → Prop
  | .inl _ => True
  | .inr _ => False

private theorem added_run_bound {O : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hw : w.Bounded 1 1) {p r : Level} (hpr : p < r) (hr : w.free {r} = 0)
    (a b c d : O) (i j : ℕ) (F : CompactTree (Name O) → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ Q : CompactForest (Name O),
      let U : CompactTree (Name O) := .fork p Q
      forestAfter p Q → U.orderedForks → U.trimKeep oldName = some (.fork p (addedForest r a b c d)) →
      U.labels = (↑(marks i ++ marks j : List (Name O)) : Multiset (Name O)) + forestLabels (addedForest r a b c d) →
      Q.windowForks {r} = r ::ₘ 0 → Q.size ≤ 14 → ‖F U‖ ≤ K) :
    ‖(.fork p (addedForest r a b c d) : CompactTree (Name O)).run w p (marks i ++ marks j) F‖ ≤
      compactRunEnvelope 3 K 4 6 := by
  let P := addedForest r a b c d
  let T : CompactTree (Name O) := .fork p P
  let l := marks (O := O) i ++ marks j
  have hP : forestAfter p P := ⟨trivial,trivial,⟨hpr,trivial,trivial,trivial⟩,trivial⟩
  have hOrd : T.orderedForks := ⟨by rintro _ _ ⟨⟩,trivial,by
    rintro _ _ ⟨⟩,trivial,by rintro _ _ ⟨⟩; exact hpr,
    by simp [scalarPairTree, orderedForks, orderedForest, twig], trivial⟩
  have hW : T.windowForks {r} = r ::ₘ 0 := by
    simp [T, P, addedForest, scalarPairTree, windowForks, CompactForest.windowForks, twig, ne_of_lt hpr]
  have hTrim : T.trimKeep oldName = some T := by
    simp [T,P,addedForest,scalarPairTree,twig,CompactTree.trimKeep,CompactForest.trimKeep,oldName]
  let F₁ U := if U.windowForks {r} = T.windowForks {r} then F U else 0
  let F₂ U := if ∃ Q, U = .fork p Q ∧ forestAfter p Q then F₁ U else 0
  let F₃ U := if U.size ≤ T.size+2*l.length then F₂ U else 0
  rw [T.run_congr_window w {r} hr p l F F₁ (fun U hU => (ite_eq_left hU).symm)]
  rw [CompactTree.run_fork_after_congr w l p P hP F₁ F₂
    (fun U hU _ => (ite_eq_left ⟨U,rfl,hU⟩).symm)]
  rw [T.run_congr_on_size w p l F₂ F₃ (fun U hU => (ite_eq_left hU).symm)]
  have htSize : T.size = 6 := rfl
  have hlSize : l.length = 4 := rfl
  have hh := run_price w hw hK (keep := oldName) (xs := l) (by
    intro z hz
    simp only [l,marks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl) <;> exact not_false)
    p T hOrd F₃ (by
      intro U hU hUtrim hUL
      by_cases hsz : U.size ≤ T.size+2*l.length
      · rw [show F₃ U = F₂ U from ite_eq_left hsz]
        by_cases he : ∃ Q, U = .fork p Q ∧ forestAfter p Q
        · rw [show F₂ U = F₁ U from ite_eq_left he]
          by_cases hw : U.windowForks {r} = T.windowForks {r}
          · rw [show F₁ U = F U from ite_eq_left hw]
            obtain ⟨Q,rfl,hQ⟩ := he
            rw [hTrim] at hUtrim
            have hw' : Q.windowForks {r} = r ::ₘ 0 := by
              simpa only [windowForks,mem_singleton_iff,ne_of_lt hpr,ite_false,hW] using hw
            apply hF Q hQ hU hUtrim hUL hw'
            rw [htSize,hlSize] at hsz
            change 1+Q.size ≤ 6+2*4 at hsz
            omega
          · simpa only [F₁,ite_eq_right hw,norm_zero] using hK
        · simpa only [F₂,ite_eq_right he,norm_zero] using hK
      · simpa only [F₃,ite_eq_right hsz,norm_zero] using hK)
  rw [htSize,hlSize] at hh
  simpa only [show (1:ℝ)+1+1=3 by norm_num] using hh

private def addedPayoff {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (M : Finset (Name O)) (p r : Level)
    (a b c d : O) (i j : ℕ) (U : CompactTree (Name O)) : ℝ :=
  if U.sharedLevel (mark i false) (mark i true) = p then
    clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
      (mixedRowCharge D ht (augmentedMixedTest D G p c d) a b i j {i} U -
        mixedProjectedCharge D ht G p a b i j M U)
  else 0

private theorem tagged_payoff_missing {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (M : Finset (Name O)) (p r : Level)
    (hp : p < 1) (hr : r < 1) (a b c d : O) (i j : ℕ)
    (S : Spine (Name O)) (P : CompactForest (Name O))
    (hS : S.excludesClock p) (hSr : S.excludesClock r)
    (h : ∃ z ∈ marks (O := O) i ++ marks j, z ∉ forestLabels P) :
    let U := S.plug (.fork p P)
    (∀ z ∈ marks (O := O) i ++ marks j, z ∈ U.labels) →
      addedPayoff D ht G M p r a b c d i j U = 0 := by
  intro U hAll
  obtain ⟨z, hz, hn⟩ := h
  have hS' : S ≠ .hole := fun e => hn (by simpa only [U,e,Spine.plug,CompactTree.labels] using hAll z hz)
  simp only [marks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl | rfl) | (rfl | rfl)
  · have he := S.sharedLevel_ne_plug_of_absent p hp (.fork p P) (mark i false) (mark i true)
      hS (fun h => hn h.1) hS'
    exact ite_eq_right he
  · have he := S.sharedLevel_ne_plug_of_absent p hp (.fork p P) (mark i false) (mark i true)
      hS (fun h => hn h.2) hS'
    exact ite_eq_right he
  · have he := S.sharedLevel_ne_plug_of_absent r hr (.fork p P) (mark j false) (mark j true)
      hSr (fun h => hn h.1) hS'
    simp only [addedPayoff, gate_miss r i j U he, zero_mul, ite_self]
  · have he := S.sharedLevel_ne_plug_of_absent r hr (.fork p P) (mark j false) (mark j true)
      hSr (fun h => hn h.2) hS'
    simp only [addedPayoff, gate_miss r i j U he, zero_mul, ite_self]

private theorem added_pointwise {O : Type} (D : Trial) (ht : 0 < D.ρ) (clock : WeakClock D)
    (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp ((siteScalarBeta D)^2)).toNNReal ≤ E)
    (S : Spine (Name O)) (hS : S.ordered 0) (hSo : S.sideOrdered)
    {p r : Level} (hpr : p < r) (hr : r < 1) (hc : S.cut 0 < p)
    (P : CompactForest (Name O)) (hP : forestAfter p P)
    (a b c d : O) (hab : a ≠ b) (i j : ℕ) (hij : i ≠ j)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hR : ∀ o ∈ R, Sum.inl o ∈ S.labels)
    (M : Finset (Name O)) (hRM : ∀ o ∈ R, Sum.inl o ∈ M)
    (hiM : ∀ b, mark i b ∈ M)
    (hM : ∀ x ∈ M, x ∈ (S.plug (.fork p P)).labels)
    (hIa : ∀ z ∈ ([a,b,c,d] : List O), Sum.inl z ∈ forestLabels P)
    (hI : ∀ k ∈ ([i,j] : List ℕ), ∀ b, mark k b ∈ forestLabels P)
    (hn : (S.plug (.fork p P)).labels.Nodup)
    (hf : (S.plug (.fork p P)).forward 0)
    (hOrd : (.fork p P : CompactTree (Name O)).orderedForks)
    (hTrim : (.fork p P : CompactTree (Name O)).trimKeep oldName = some (.fork p (addedForest r a b c d)))
    (hAb : (.fork p (addedForest r a b c d) : CompactTree (Name O)).sharedLevel (.inl a) (.inl b) = r)
    (hCd : (.fork p (addedForest r a b c d) : CompactTree (Name O)).sharedLevel (.inl c) (.inl d) = p)
    (hW : P.windowForks {r} = r ::ₘ 0) (hsize : P.size ≤ 14) :
    ‖addedPayoff D ht G M p r a b c d i j (S.plug (.fork p P))‖ ≤
      (6*(scalarLip E 14 * scalarFieldSquareConstant (siteScalarBeta D) * (varianceMap D p : ℝ))) *
        (√(∫ ω, rawPrefixRead D S (fun v => (G v)^2) ω * Energy.drawThermal D p ω ∂Path.law D) *
          √(physicalThermalSquare D p)) := by
  let T : CompactTree (Name O) := .fork p P
  let U := S.plug T
  have hPos : 0 ≤ (6*(scalarLip E 14 * scalarFieldSquareConstant (siteScalarBeta D) * (varianceMap D p : ℝ))) *
        (√(∫ ω, rawPrefixRead D S (fun v => (G v)^2) ω * Energy.drawThermal D p ω ∂Path.law D) *
          √(physicalThermalSquare D p)) := by
    unfold scalarFieldSquareConstant
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (scalarLip E 14).coe_nonneg (Real.sqrt_nonneg _)) (varianceMap D p).property.1))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change ‖addedPayoff D ht G M p r a b c d i j U‖ ≤ _
  by_cases hi : U.sharedLevel (mark i false) (mark i true) = p
  · by_cases hj : U.sharedLevel (mark j false) (mark j true) = r
    · have hnP : (forestLabels P).Nodup :=
        (Multiset.nodup_add.mp (by rwa [← Spine.plug_labels] : (S.labels+T.labels).Nodup)).2.1
      have hP' : P.forward p := forwardForest p P (Deletion.from_strict hOrd).2
      have hCount (z : O) (hz : z ∈ [a,b,c,d]) :
          @Multiset.count _ (Classical.decEq _) (.inl z) T.labels = 1 :=
        @Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hnP (hIa z hz)
      have hAB := (T.trim_pair_geometry oldName _ hOrd (x := .inl a) (y := .inl b) trivial trivial
        (hCount a (by simp)) (hCount b (by simp)) hTrim).2.trans hAb
      have hCD := (T.trim_pair_geometry oldName _ hOrd (x := .inl c) (y := .inl d) trivial trivial
        (hCount c (by simp)) (hCount d (by simp)) hTrim).2.trans hCd
      have hiP := hI i (by simp)
      have hjP := hI j (by simp)
      have hi' := (S.level_in_plug T hn (hiP false) (hiP true)).symm.trans hi
      have hj' := (S.level_in_plug T hn (hjP false) (hjP true)).symm.trans hj
      have hp := hpr.trans hr
      have hSep := CompactForest.separated_of_after_shared p hp _ _ P hP hi'
      have hSepCD := CompactForest.separated_of_after_shared p hp _ _ P hP hCD
      obtain ⟨V,hV,haV,hbV,hClockV⟩ := shared_child P hnP hpr hr (.inl a) (.inl b) hAB
      obtain ⟨W,hW',hiW,hjW,hClockW⟩ := shared_child P hnP hpr hr (mark j false) (mark j true) hj'
      have hVW := unique_clock_child P r (by rw [hW]; simp) hV hW' hClockV hClockW
      have hJV (b : Bool) : mark j b ∈ V.labels := by rw [hVW]; cases b; exact hiW; exact hjW
      have hScalar := fork_scalar_bound D clock E hE he S hS p hc P 14 hsize
        a b hab i j hij V hV haV hbV hJV hiP hSep hn hf
      have hPhysical := fork_physical_bound D ht S hS hSo p hp hc.le P hP' a c d i
        (hIa a (by simp)) (hIa c (by simp)) (hIa d (by simp)) hiP hSepCD hSep
        G R hG hR M hRM hiM hi hn hM hf
      have hGate := norm_clockGateProduct_le_one (hardClockGate_range r) (mixedSplitGates i j) U
      unfold addedPayoff
      rw [ite_eq_left hi, norm_mul, mixedRowCharge, mixedProjectedCharge, ← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hGate).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul hScalar hPhysical (abs_nonneg _) ((abs_nonneg _).trans hScalar)
    · simpa only [addedPayoff, gate_miss r i j U hj, zero_mul, ite_self, norm_zero] using hPos
  · simpa only [addedPayoff, ite_eq_right hi, norm_zero] using hPos

private abbrev AugmentedName (h : ℕ) := JointName h ⊕ Bool

private def earlierObservations {h : ℕ} (t : JointTimes h) : Observations (Name (AugmentedName h)) :=
  renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast t.1)

private theorem earlier_mem {h : ℕ} (t : JointTimes h) (z : Name (AugmentedName h)) :
    z ∈ (comb (earlierObservations t)).labels ↔
      ∃ k : Fin h, ∃ b : Bool, z = .inl (.inl (some k,b)) := by
  rw [comb_labels_side, Multiset.mem_coe]
  simp only [earlierObservations, jointPast, renameObservations, List.map_ofFn, List.mem_flatMap,
    List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false, renameObserved, jointInclusion,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, ⟨k,rfl⟩, hz⟩
    exact hz.elim (fun h => ⟨k,false,h⟩) (fun h => ⟨k,true,h⟩)
  · rintro ⟨k,b,rfl⟩
    refine ⟨_, ⟨k,rfl⟩, ?_⟩
    cases b <;> simp

private theorem earlier_nodup {h : ℕ} (t : JointTimes h) :
    (comb (earlierObservations t)).labels.Nodup := by
  rw [comb_labels_side, Multiset.coe_nodup]
  have he : (earlierObservations t).flatMap (fun z => [z.2.1, z.2.2]) =
      ((jointPast t.1).flatMap (fun z => [z.2.1, z.2.2])).map
        (renameObserved (jointInclusion (JointName h))) := by
    simp [earlierObservations, renameObservations, List.flatMap_map, List.map_flatMap]
  rw [he, List.nodup_map_iff (renameObserved_injective (jointInclusion (JointName h)).injective)]
  exact earlier_names t.1

private theorem augmented_comb {O : Type} (B : Observations (Name O))
    (p r : Level) (a b c d : O) :
    combTree (.inl a) (.inl b) r (B ++ [(p,.inl c,.inl d)]) =
      (comb B).plug (.fork p (addedForest r a b c d)) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,u,v⟩ := z
    rw [List.cons_append, comb_cons, ih]
    rfl

private theorem added_weights (D : Trial) [IsFiniteMeasure (freeMeasure D)] :
    (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 1 := by
  have hs := D.floorRange.1.le
  have ht : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hm : (freeMeasure D).real univ = 1-D.s := by
    rw [measureReal_def, show freeMeasure D univ = ENNReal.ofReal (1-D.s) from
      parisiFreeMeasure_univ D.profile.val D.s, ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  rw [Real.norm_of_nonneg hs, hm, show D.s+(1-D.s)=1 by ring] at hw
  exact ⟨zero_le_one,zero_le_one,hw.left,hw.right,hw.free.trans (sub_le_self _ hs)⟩

private theorem projected_names_mem {O P : Type} (e : O ↪ P) (R : Finset O) (i : ℕ) (z : Name P) :
    z ∈ projectedNames e R i ↔ (∃ o ∈ R, z = .inl (e o)) ∨ z = mark i false ∨ z = mark i true := by
  simp only [projectedNames, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk, mixedOldLabel, Finset.mem_insert, Finset.mem_singleton, eq_comm (a := z)]

private theorem added_replacement_bound {s : ShortScope} {n h : ℕ}
    {x : ShortCase s n} (f : ShortFrame x) (t : JointTimes h) (G : JointTest h x.D.N)
    (hd : t ∈ jointDomain x.D h (· ≤ ·)) (hPast : ∀ k, t.1 k < t.2)
    (hG : shortTieIgnores x.D G) (r : Level) (hpr : t.2 < r) (hr : r < 1)
    (i j : ℕ) (hij : i ≠ j)
    (E : ℝ≥0) (hE : 1 ≤ E) (he : (Real.exp ((siteScalarBeta x.D)^2)).toNNReal ≤ E)
    (C : ℝ) (hC : scalarFieldSquareConstant (siteScalarBeta x.D) ≤ C) :
    |shortReplacement f t G i j true .added r| ≤
      compactRunEnvelope 3 (6 * scalarLip E 14 * C) 4 6 * Real.sqrt (shortEnergy x.D t G) *
        shortArm x.D t 0 .added := by
  let D := x.D
  let p := t.2
  let e := jointInclusion (JointName h)
  let a := e (none,false)
  let b := e (none,true)
  let c : AugmentedName h := .inr false
  let d : AugmentedName h := .inr true
  let B := earlierObservations t
  let S := comb B
  let P := addedForest r a b c d
  let l := marks (O := AugmentedName h) i ++ marks j
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let H (y : AugmentedName h → Configuration D.N) := G (y ∘ e)
  let R₀ : Finset (JointName h) := Finset.univ.filter (fun o => o.1.isSome)
  let R := R₀.map e
  let M := projectedNames e R₀ i
  let F := addedPayoff D f.ht.1 H M p r a b c d i j
  let F' (U : CompactTree (Name (AugmentedName h))) :=
    if ∀ z ∈ l, z ∈ U.labels then F U else 0
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  have hAtom (q : Level) : w.free {q} = 0 :=
    trialCenterAtomless x.O D (by rw [x.time.1,x.time.2.2.1]; exact x.hρ) x.penalty q
  have hDT : (List.ofFn t.1 ++ [p]).Pairwise (· ≤ ·) ∧
      ∀ q ∈ List.ofFn t.1 ++ [p], q ∈ Ioo (0:Level) 1 ∩ freeSupport D := hd
  have hp : p ∈ Ioo (0:Level) 1 := (hDT.2 p (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hClocks : B.map Prod.fst = List.ofFn t.1 := by
    simp [B,earlierObservations,renameObservations_clocks,jointPast,List.map_ofFn,Function.comp_def]
  have hPairs : (0 :: B.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [hClocks, List.pairwise_cons]
    exact ⟨fun q _ => q.property.1, (List.pairwise_append.mp hDT.1).1⟩
  have hBefore : ∀ q ∈ B.map Prod.fst, q < p := by
    rw [hClocks]
    intro q hq
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
    exact hPast k
  obtain ⟨hS,hSo,hCut,hExc,hForward⟩ := comb_prefix B 0 p hPairs hBefore hp.1
  have hl : l.Nodup := by simp [l,marks,mark,hij]
  have hNew : ∀ z ∈ l, z ∉ forestLabels P := by
    intro z hz
    simp only [l,marks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl) <;>
      simp [P,addedForest,forestLabels,scalarPairTree,CompactTree.labels,twig,mark]
  have hEq : shortReplacement f t G i j true .added r = (S.plug (.fork p P)).run w 0 l F := by
    simp only [shortReplacement, ite_true, jointAugment, class_added]
    rw [augmented_comb]
    rfl
  rw [hEq, CompactTree.run_labels w 0 l _ F F' (fun U hU => (ite_eq_left (by
    intro z hz
    rw [hU]
    exact Multiset.mem_add.mpr (.inl hz))).symm)]
  rw [localize_run w 0 (p := p) hpr (hAtom p) (hAtom r) S (hExc p le_rfl) (hExc r hpr.le) P l l hl
    (fun _ hz => hz) hNew F' (fun U Q hU hUr hMiss => by
      by_cases hh : ∀ z ∈ l, z ∈ (U.plug (.fork p Q)).labels
      · rw [show F' (U.plug (.fork p Q)) = F (U.plug (.fork p Q)) from ite_eq_left hh]
        exact tagged_payoff_missing D f.ht.1 H M p r hp.2 hr a b c d i j U Q hU hUr hMiss hh
      · exact ite_eq_right hh)]
  have hSread : (∫ ω, rawPrefixRead D S (fun v => (H v)^2) ω * Energy.drawThermal D p ω ∂Path.law D) =
      shortEnergy D t G := by
    unfold shortEnergy
    apply integral_congr_ae
    have hN : 2 ≤ D.N := by
      change 2 ≤ x.D.N
      rw [f.size]
      exact Nat.add_le_add_right f.hm 1
    filter_upwards [Energy.drawThermal_eq D hN f.ht.1 p] with ω hω
    rw [hω]
    exact congrArg (fun v => v * _) (side_average_rename D t (fun v => (G v)^2) ω)
  let A := (6 * scalarLip E 14 * C) * (varianceMap D p : ℝ) *
    (√(shortEnergy D t G) * √(physicalThermalSquare D p))
  have hC₀ : 0 ≤ C := (Real.sqrt_nonneg _).trans hC
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (scalarLip E 14).coe_nonneg) hC₀)
    (varianceMap D p).property.1) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hH : ∀ v u, (∀ o ∈ R, v o = u o) → H v = H u := by
    intro v u heq
    apply hG
    intro o ha hb
    have h : o.1.isSome = true := by
      rcases o with ⟨(k | _),flag⟩
      · cases flag
        · exact (ha rfl).elim
        · exact (hb rfl).elim
      · rfl
    exact heq _ (Finset.mem_map.mpr ⟨o, by simp [R₀,h], rfl⟩)
  have hNames (o : AugmentedName h) (ho : o ∈ R) : Sum.inl o ∈ S.labels := by
    obtain ⟨⟨k,flag⟩, hk, rfl⟩ := Finset.mem_map.mp ho
    cases k with
    | none => simp [R₀] at hk
    | some k => exact (earlier_mem t _).mpr ⟨k,flag,rfl⟩
  have hRM (o : AugmentedName h) (ho : o ∈ R) : Sum.inl o ∈ M := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp ho
    exact (projected_names_mem e R₀ i _).mpr (.inl ⟨k,hk,rfl⟩)
  have hIM (flag : Bool) : mark i flag ∈ M := by
    apply (projected_names_mem e R₀ i _).mpr
    cases flag <;> simp
  have hPrice := added_run_bound w (added_weights D) hpr (hAtom r) a b c d i j
    (fun U => F' (S.plug U)) hA (by
      intro Q T hQ hOrd hTrim hL hWindow hsz
      have hNamesQ (z : Name (AugmentedName h)) (hz : z ∈ forestLabels P) : z ∈ forestLabels Q := by
        change z ∈ T.labels
        rw [hL]
        exact Multiset.mem_add.mpr (.inr hz)
      have hTags (z : Name (AugmentedName h)) (hz : z ∈ l) : z ∈ forestLabels Q := by
        change z ∈ T.labels
        rw [hL]
        exact Multiset.mem_add.mpr (.inl hz)
      have hN : (S.plug T).labels.Nodup := by
        rw [Spine.plug_labels, hL, Multiset.nodup_add, Multiset.nodup_add]
        refine ⟨earlier_nodup t, ⟨hl, ?_, ?_⟩, ?_⟩
        · simp [addedForest,scalarPairTree,forestLabels,CompactTree.labels,twig,a,b,c,d,e,jointInclusion]
        · exact Multiset.disjoint_left.mpr fun {z} hz => hNew z hz
        · simp [Multiset.disjoint_left,show S = comb (earlierObservations t) from rfl,earlier_mem,
            addedForest,scalarPairTree,forestLabels,CompactTree.labels,twig,marks,mark,a,b,c,d,e,jointInclusion]
      have hM (z : Name (AugmentedName h)) (hz : z ∈ M) : z ∈ (S.plug T).labels := by
        rw [Spine.plug_labels]
        rcases (projected_names_mem e R₀ i z).mp hz with ⟨o,ho,rfl⟩ | (rfl | rfl)
        · exact Multiset.mem_add.mpr (.inl (hNames (e o) (Finset.mem_map.mpr ⟨o,ho,rfl⟩)))
        · exact Multiset.mem_add.mpr (.inr (hTags _ (by simp [l,marks])))
        · exact Multiset.mem_add.mpr (.inr (hTags _ (by simp [l,marks])))
      have hQForward : Q.forward p := forwardForest p Q (Deletion.from_strict hOrd).2
      have hf := hForward Q hQForward
      have hIa (z : AugmentedName h) (hz : z ∈ [a,b,c,d]) : Sum.inl z ∈ forestLabels Q := by
        apply hNamesQ
        simp [P,addedForest,scalarPairTree,forestLabels,CompactTree.labels,twig] at hz ⊢
        tauto
      have hI (k : ℕ) (hk : k ∈ [i,j]) (flag : Bool) : mark k flag ∈ forestLabels Q := by
        apply hTags
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl | rfl <;> cases flag <;> simp [l,marks]
      have hBound := added_pointwise D f.ht.1 f.hc E hE he S hS hSo hpr hr hCut Q hQ a b c d
        (by simp [a,b,e,jointInclusion]) i j hij H R hH hNames M hRM hIM hM hIa hI hN hf hOrd hTrim
        (by simp [addedForest,scalarPairTree,sharedLevel,sharedLevelForest,forestLabels,CompactTree.labels,
          twig,a,b,c,d,e,jointInclusion])
        (by simp [addedForest,scalarPairTree,sharedLevel,sharedLevelForest,forestLabels,CompactTree.labels,
          twig,a,b,c,d,e,jointInclusion])
        hWindow hsz
      change ‖F' (S.plug T)‖ ≤ A
      rw [show F' (S.plug T) = F (S.plug T) from ite_eq_left
        (fun z hz => S.mem_plug T (hTags z hz))]
      change ‖addedPayoff D f.ht.1 H M p r a b c d i j (S.plug T)‖ ≤ A
      rw [hSread] at hBound
      refine hBound.trans ?_
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (scalarLip E 14).coe_nonneg)
          (varianceMap D p).property.1) (by norm_num : (0:ℝ) ≤ 6)
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using hh)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [← Real.norm_eq_abs]
  refine hPrice.trans ?_
  unfold A
  simp only [compactRunEnvelope, Nat.reduceAdd, shortArm]
  have hcdf : 0 ≤ cdf D p := parisiCDF_nonneg D.profile.val p
  have hcoef : 0 ≤ (3:ℝ)*6^2*(3*8^2*(3*10^2*(3*12^2*(6*(scalarLip E 14:ℝ)*C)))) := by positivity
  calc
    _ = (3:ℝ)*6^2*(3*8^2*(3*10^2*(3*12^2*(6*(scalarLip E 14:ℝ)*C)))) *
        √(shortEnergy D t G) * ((varianceMap D p:ℝ)*√(physicalThermalSquare D p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hcdf) (Real.sqrt_nonneg _))
      (mul_nonneg hcoef (Real.sqrt_nonneg _))

private theorem scalar_speed_bound (D : Trial) : scalarSpeed D ≤ 2*D.β^2 := by
  have hN : (0:ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hOld : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hField : fieldSpeed D.β D.ρ ≤ D.β^2 := by
    unfold fieldSpeed
    exact mul_le_of_le_one_right (sq_nonneg _) D.timeRange.2
  have hIncident : incidentVariance D ≤ D.β^2 := by
    unfold incidentVariance
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ D.β^2 * oldTime D * (D.N:ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (mul_nonneg (sq_nonneg _) hOld)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (oldTimeBound D)) hN.le
  unfold scalarSpeed
  linarith only [hField,hIncident]

public theorem ShortNewArm : SKSharp.ShortNewArmStatement := by
  intro hLimit β hβ
  let E := (Real.exp (2*β^2)).toNNReal
  let C := scalarFieldSquareConstant (Real.sqrt (2*β^2))
  have hE : 1 ≤ E := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_mono (Real.one_le_exp (by positivity))
  let K := compactRunEnvelope 3 (6 * scalarLip E 14 * C) 4 6
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt K (one_lt_two : (1:ℝ) < 2)
  refine ⟨a, ?_⟩
  intro s n x f hEq h t hDom hPast G hG L _ _ i hi j hj hij aug
  have hp : t.2 < 1 := (hDom.2 t.2 (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  have hArm : 0 ≤ shortArm x.D t L .added :=
    mul_nonneg (add_nonneg (parisiCDF_nonneg x.D.profile.val _) (varianceMap x.D t.2).property.1)
      (Real.sqrt_nonneg _)
  cases aug with
  | false =>
    rw [original_added_zero f t G i j hij hp, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hArm
  | true =>
    have hSpeed := scalar_speed_bound x.D
    rw [hEq] at hSpeed
    have hβ' : (siteScalarBeta x.D)^2 = scalarSpeed x.D := Real.sq_sqrt f.hc.2.2.1.le
    have he : (Real.exp ((siteScalarBeta x.D)^2)).toNNReal ≤ E := by
      rw [hβ']
      exact Real.toNNReal_mono (Real.exp_le_exp.mpr hSpeed)
    have hField : scalarFieldSquareConstant (siteScalarBeta x.D) ≤ C := by
      have h₀ : 0 ≤ 2*β^2 := by positivity
      have hS : siteScalarBeta x.D ≤ Real.sqrt (2*β^2) := Real.sqrt_le_sqrt hSpeed
      unfold C scalarFieldSquareConstant
      gcongr <;> exact Real.sqrt_nonneg _
    have hn : (𝓝[>] t.2).NeBot := nhdsWithin_Ioi_neBot' ⟨1,hp⟩ le_rfl
    let _ := hn
    have hLimit' := (hLimit f h t hDom hPast G hG i hi j hj hij .added).abs
    have hEst : |shortResidual f t G i j true .added| ≤ K * √(shortEnergy x.D t G) *
        shortArm x.D t L .added := by
      apply le_of_tendsto hLimit'
      filter_upwards [self_mem_nhdsWithin (s := Ioi t.2),
        nhdsWithin_le_nhds (Iio_mem_nhds hp)] with r hpr hr
      exact added_replacement_bound f t G hDom hPast hG r hpr hr i j hij E hE he C hField
    have hPow : K ≤ (2:ℝ)^(a*(h+1)^2) :=
      ha.le.trans (pow_le_pow_right₀ (by norm_num) (by
        conv_lhs => rw [← Nat.mul_one a]
        exact Nat.mul_le_mul_left a (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero h)))))
    exact hEst.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPow (Real.sqrt_nonneg _)) hArm)

end
end SKSharp.Short.Proofs
