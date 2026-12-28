module
public import SKUpper.Route.Marked.SingleSeparateCurrentCut
public import SKUpper.Route.Marked.TaggedTiedFourEntranceFubini
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper.Route

open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false

private theorem currentWeight_measurable {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (C : Finset ι) (e : ι → X → ℝ) (m : X → ℝ)
    (hm : Measurable m) (he : ∀ i, Measurable (e i)) (i j : Option ι) :
    Measurable (fun x => currentChildWeight C (fun l => e l x) (m x) i j) := by
  cases i <;> cases j <;> simp only [currentChildWeight]
  · exact (hm.pow_const 2).mul (Finset.measurable_prod _ (fun l _ => he l))
  · exact hm.mul (Finset.measurable_prod _ (fun l _ => he l))
  · exact hm.mul (Finset.measurable_prod _ (fun l _ => he l))
  · exact Finset.measurable_prod _ (fun l _ => he l)

private theorem currentBilinear_measurable {X : Type*} [MeasurableSpace X] {v k : ℕ}
    (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → X → ℝ) (m : X → ℝ) (f g : X → Option (Fin (v+1)) → ℝ)
    (hm : Measurable m) (he : ∀ i, Measurable (e i))
    (hf : ∀ i, Measurable (fun x => f x i)) (hg : ∀ i, Measurable (fun x => g x i)) :
    Measurable (fun x => currentChildBilinear T q (fun i => e i x) (m x) (f x) (g x)) := by
  unfold currentChildBilinear
  exact Finset.measurable_sum _ (fun z _ =>
    ((currentWeight_measurable _ e m hm he z.1 z.2).mul (hf z.1)).mul (hg z.2))

private theorem currentWeight_norm_le {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (e : ι → ℝ) (m : ℝ) (hm : ‖m‖ ≤ 1) (he : ∀ i, ‖e i‖ ≤ 1) (i j : Option ι) :
    ‖currentChildWeight C e m i j‖ ≤ 1 := by
  have prod (A : Finset ι) : ‖∏ l ∈ A, e l‖ ≤ 1 := by
    rw [Real.norm_eq_abs,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => (Real.norm_eq_abs _).symm ▸ he k)
  have mul {x y : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
    rw [norm_mul,← one_mul (1:ℝ)]
    exact mul_le_mul hx hy (norm_nonneg _) zero_le_one
  cases i <;> cases j <;> simp only [currentChildWeight]
  · exact mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hm) (prod _)
  · exact mul hm (prod _)
  · exact mul hm (prod _)
  · exact prod _

private theorem currentBilinear_norm_le {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ)
    (hm : ‖m‖ ≤ 1) (he : ∀ i, ‖e i‖ ≤ 1) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖currentChildBilinear T q e m f g‖ ≤ (taggedCutPairs T q).card := by
  unfold currentChildBilinear
  calc
    _ ≤ ∑ p ∈ taggedCutPairs T q, ‖currentChildWeight (taggedVertexChildren T q) e m p.1 p.2 * f p.1 * g p.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ taggedCutPairs T q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [norm_mul]
      have h1 := currentWeight_norm_le (taggedVertexChildren T q) e m hm he p.1 p.2
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hg p.2)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hf p.1)).trans h1)
    _ = _ := by simp

set_option maxHeartbeats 900000 in

theorem singleSeparateCurrent_transition_eq_childDerivatives {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1)
    (hatom : (freeMeasure D) {H.skeleton.level q} = 0) (hd : 0 < scalarSpeed D)
    (m : ℝ → ℝ) (e : Fin (H.vertices+1) → ℝ → ℝ)
    (old : ℝ → Fin (H.vertices+1) → Fin k → ℝ)
    (rank : ℝ → Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (hOld : ∀ x i, i ∈ taggedVertexChildren H.skeleton q → ∀ a,
      ¬onAncestry H.skeleton i (H.skeleton.terminal a) → old x i a = 0)
    (he : ∀ x i, i ∈ taggedVertexChildren H.skeleton q →
      HasDerivAt (e i) (singleSeparateEndpointScore (D := D) H (old x) (rank x) i -
        cdf D (H.skeleton.level q) * m x * e i x) x)
    (mMeas : Measurable m) (eMeas : ∀ i, Measurable (e i))
    (oMeas : ∀ i j, Measurable (fun x => old x i j))
    (rMeas : ∀ i, Measurable (fun z : ℝ × AddressChoice H.vertices => rank z.1 i z.2))
    (mBound : ∀ x, ‖m x‖ ≤ 1) (eBound : ∀ i x, ‖e i x‖ ≤ 1)
    (oBound : ∀ x i j, ‖old x i j‖ ≤ 1) (rBound : ∀ x i a, ‖rank x i a‖ ≤ 1) :
    let p := H.skeleton.level q
    let F := fun u x => singleSeparateCurrentRead (D := D) H q (fun i => e i x) (m x) (old x) (rank x) u
    oldAndCurrentIntegral (D := D) H (fun u => scalarColumnTransition D 0 (varianceMap D p) (F u) 0) =
      scalarColumnTransition D 0 (varianceMap D p) (fun x =>
        taggedChildPairSum (taggedVertexChildren H.skeleton q)
          (fun i => e i x) (fun i => deriv (e i) x) (fun i => deriv (e i) x)) 0 := by
  intro p F
  let T := H.skeleton
  let Y := AddressChoice H.vertices
  let O (x : ℝ) (i : Fin k) := currentOldEnds (old x) i
  let N (x : ℝ) (a : Y) := currentRankEnds (D := D) T q (rank x) a
  have cut : MeasurableSet {a : Y | choiceAddress D T a = (q,T.level q)} :=
    measurableSet_eq_fun (measurable_choiceAddress D T) (measurable_const (a := (q,T.level q)))
  have oM (j : Fin k) (i : Option (Fin (H.vertices+1))) : Measurable (fun x => O x j i) := by
    cases i with
    | none => exact measurable_const
    | some i => exact oMeas i j
  have nM (i : Option (Fin (H.vertices+1))) : Measurable (fun z : ℝ × Y => N z.1 z.2 i) := by
    cases i with
    | none => exact Measurable.ite (measurable_snd cut) measurable_const measurable_const
    | some i => exact rMeas i
  have oB (x : ℝ) (j : Fin k) (i : Option (Fin (H.vertices+1))) : ‖O x j i‖ ≤ 1 := by
    cases i with
    | none => simp [O,currentOldEnds]
    | some i => exact oBound x i j
  have nB (x : ℝ) (a : Y) (i : Option (Fin (H.vertices+1))) : ‖N x a i‖ ≤ 1 := by
    cases i with
    | none => simp only [N,currentRankEnds]; split_ifs <;> norm_num
    | some i => exact rBound x i a
  have bound (u : WithinMove H.vertices k) (x : ℝ) :
      ‖F u x‖ ≤ max 1 ((taggedCutPairs T q).card : ℝ) := by
    have cur (l r : Option (Fin (H.vertices+1)) → ℝ) (hl : ∀ i, ‖l i‖ ≤ 1)
        (hr : ∀ i, ‖r i‖ ≤ 1) :
        ‖currentChildBilinear T q (fun i => e i x) (m x) l r‖ ≤ max 1 ((taggedCutPairs T q).card : ℝ) :=
      (currentBilinear_norm_le T q _ _ l r (mBound x) (fun i => eBound i x) hl hr).trans (le_max_right _ _)
    cases u with
    | oldPair l j ne => exact cur _ _ (oB x l) (oB x j)
    | oldFresh l a => exact cur _ _ (oB x l) (nB x a)
    | separate a b => exact cur _ _ (nB x a) (nB x b)
    | same a =>
      apply le_trans _ (le_max_left _ _)
      change ‖if choiceAddress D T a = (q,T.level q) then
        (m x)^2 * ∏ i ∈ taggedVertexChildren T q, e i x else 0‖ ≤ 1
      split_ifs
      · exact currentWeight_norm_le _ _ _ (mBound x) (fun i => eBound i x) none none
      · norm_num
    | branch _ _ => exact (by norm_num : ‖(0:ℝ)‖ ≤ 1).trans (le_max_left _ _)
  have oldM (i j : Fin k) (ne : i ≠ j) : Measurable (F (.oldPair i j ne)) :=
    currentBilinear_measurable T q e m (fun x => O x i) (fun x => O x j) mMeas eMeas (oM i) (oM j)
  have freshM (i : Fin k) : Measurable (fun z : ℝ × Y => F (.oldFresh i z.2) z.1) :=
    currentBilinear_measurable T q (fun j (z : ℝ × Y) => e j z.1) (fun z => m z.1)
      (fun z => O z.1 i) (fun z => N z.1 z.2) (mMeas.comp measurable_fst)
      (fun j => (eMeas j).comp measurable_fst) (fun j => (oM i j).comp measurable_fst) nM
  have sepM : Measurable (fun z : ℝ × (Y × Y) => F (.separate z.2.1 z.2.2) z.1) :=
    currentBilinear_measurable T q (fun j (z : ℝ × (Y × Y)) => e j z.1) (fun z => m z.1)
      (fun z => N z.1 z.2.1) (fun z => N z.1 z.2.2) (mMeas.comp measurable_fst)
      (fun j => (eMeas j).comp measurable_fst)
      (fun j => (nM j).comp (measurable_fst.prodMk measurable_snd.fst))
      (fun j => (nM j).comp (measurable_fst.prodMk measurable_snd.snd))
  have sameM : Measurable (fun z : ℝ × Y => F (.same z.2) z.1) :=
    Measurable.ite (measurable_snd cut)
      ((currentWeight_measurable (taggedVertexChildren T q) e m mMeas eMeas none none).comp measurable_fst)
      measurable_const
  have hRank (x : ℝ) (i : Fin (H.vertices+1)) : Integrable (rank x i) (addressRankMeasure D T) := by
    let _ := Marked.finite_addressRankMeasure D T
    exact Integrable.of_bound ((rMeas i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall (rBound x i))
  rw [oldAndCurrentIntegral_scalarEntranceFubini H (varianceMap D p) hd bound oldM freshM sepM sameM]
  congr 1
  funext x
  exact singleSeparateCurrent_eq_childDerivatives H q hq hatom (m x) x e (old x) (rank x)
    (hOld x) (hRank x) (he x)

end SKUpper.Route
