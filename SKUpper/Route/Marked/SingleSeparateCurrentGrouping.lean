module
public import SKUpper.Route.TaggedMixedChildCutSums
public import SKUpper.Route.TaggedMixedChildStructural
public import SKUpper.Route.TaggedSingleChildIntegral
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildElimination
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper.Route

open TaggedEarlierV3
open private childPairSum_symm from SKUpper.Route.TaggedMixedChildRank
open private taggedInCutPart_unique taggedCutPartSet_some from SKUpper.Route.TaggedMixedChildPlacement
open private oldAndCurrentIntegral_congr from SKUpper.Assemblies.III.TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false

def currentChildWeight {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (e : ι → ℝ) (m : ℝ) : Option ι → Option ι → ℝ
  | none, none => m^2 * ∏ i ∈ C, e i
  | some i, none | none, some i => m * ∏ j ∈ C.erase i, e j
  | some i, some j => ∏ l ∈ (C.erase i).erase j, e l

def currentChildBilinear {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ) : ℝ :=
  ∑ h ∈ taggedCutPairs T q, currentChildWeight (taggedVertexChildren T q) e m h.1 h.2 * f h.1 * g h.2

private theorem currentChildBilinear_comm {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ) :
    currentChildBilinear T q e m f g = currentChildBilinear T q e m g f := by
  unfold currentChildBilinear
  simp only [taggedCutPairs_sum,currentChildWeight]
  have pair (f g : Option (Fin (v+1)) → ℝ) :
      taggedDistinctChildSum (taggedVertexChildren T q) (fun i j =>
        (∏ l ∈ ((taggedVertexChildren T q).erase i).erase j, e l) * f (some i) * g (some j)) =
      taggedChildPairSum (taggedVertexChildren T q) e (fun i => f (some i)) (fun j => g (some j)) := by
    unfold taggedDistinctChildSum taggedChildPairSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pair,pair,childPairSum_symm (taggedVertexChildren T q) e (fun i => f (some i))]
  have hm : (∑ i ∈ taggedVertexChildren T q,
        ((m * ∏ j ∈ (taggedVertexChildren T q).erase i, e j) * f (some i) * g none +
          (m * ∏ j ∈ (taggedVertexChildren T q).erase i, e j) * f none * g (some i))) =
      ∑ i ∈ taggedVertexChildren T q,
        ((m * ∏ j ∈ (taggedVertexChildren T q).erase i, e j) * g (some i) * f none +
          (m * ∏ j ∈ (taggedVertexChildren T q).erase i, e j) * g none * f (some i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hm]
  ring

private theorem sum_currentChildBilinear_right {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f : Option (Fin (v+1)) → ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → Option (Fin (v+1)) → ℝ) :
    (∑ a ∈ s, currentChildBilinear T q e m f (g a)) =
      currentChildBilinear T q e m f (fun i => ∑ a ∈ s, g a i) := by
  unfold currentChildBilinear
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem integral_currentChildBilinear_right {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f : Option (Fin (v+1)) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → Option (Fin (v+1)) → ℝ)
    (hg : ∀ i, Integrable (fun a => g a i) μ) :
    (∫ a, currentChildBilinear T q e m f (g a) ∂μ) =
      currentChildBilinear T q e m f (fun i => ∫ a, g a i ∂μ) := by
  unfold currentChildBilinear
  rw [integral_finsetSum _ (fun i _ => (hg i.2).const_mul _)]
  simp only [integral_const_mul]

private theorem currentChildBilinear_sub {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ) :
    currentChildBilinear T q e m f f - 2 * currentChildBilinear T q e m f g +
      currentChildBilinear T q e m g g =
      currentChildBilinear T q e m (fun i => f i - g i) (fun i => f i - g i) := by
  have h : currentChildBilinear T q e m (fun i => f i - g i) (fun i => f i - g i) =
      currentChildBilinear T q e m f f - currentChildBilinear T q e m f g -
        currentChildBilinear T q e m g f + currentChildBilinear T q e m g g := by
    unfold currentChildBilinear
    simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h,currentChildBilinear_comm T q e m g f]
  ring

def currentOldEnds {v k : ℕ} (old : Fin (v+1) → Fin k → ℝ) (a : Fin k) :
    Option (Fin (v+1)) → ℝ
  | none => 0
  | some i => old i a

def currentRankEnds {v k : ℕ} {D : Trial} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (rank : Fin (v+1) → AddressChoice v → ℝ) (a : AddressChoice v) : Option (Fin (v+1)) → ℝ
  | none => if choiceAddress D T a = (q,T.level q) then 1 else 0
  | some i => rank i a

def singleSeparateCurrentRead {D : Trial} {k : ℕ} (H : HistoryTree k) (q : Fin (H.vertices+1))
    (e : Fin (H.vertices+1) → ℝ) (m : ℝ)
    (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (u : WithinMove H.vertices k) : ℝ :=
  let T := H.skeleton
  let cut := currentChildBilinear T q e m
  let O := currentOldEnds old
  let N := currentRankEnds (D := D) T q rank
  match u with
  | .oldPair a b _ => cut (O a) (O b)
  | .oldFresh a b => cut (O a) (N b)
  | .separate a b => cut (N a) (N b)
  | .same a => if choiceAddress D T a = (q,T.level q) then
      m^2 * ∏ i ∈ taggedVertexChildren T q, e i else 0
  | .branch _ _ => 0

def singleSeparateEndpointScore {D : Trial} {k : ℕ} (H : HistoryTree k)
    (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (i : Fin (H.vertices+1)) : ℝ :=
  (∑ a, old i a) - ∫ a, rank i a ∂addressRankMeasure D H.skeleton

set_option maxHeartbeats 1200000 in

theorem singleSeparateCurrent_signedGrouping {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (hatom : (freeMeasure D) {H.skeleton.level q} = 0)
    (e : Fin (H.vertices+1) → ℝ) (m : ℝ)
    (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (hOld : ∀ i ∈ taggedVertexChildren H.skeleton q, ∀ a,
      ¬ onAncestry H.skeleton i (H.skeleton.terminal a) → old i a = 0)
    (hRank : ∀ i, Integrable (rank i) (addressRankMeasure D H.skeleton)) :
    let C := taggedVertexChildren H.skeleton q
    let a := vertexCharge D H.skeleton q
    let c := cdf D (H.skeleton.level q)
    let f := singleSeparateEndpointScore (D := D) H old rank
    oldAndCurrentIntegral (D := D) H (singleSeparateCurrentRead (D := D) H q e m old rank) =
      taggedChildPairSum C e f f -
        2 * a * m * (∑ i ∈ C, f i * ∏ j ∈ C.erase i, e j) +
        (a^2 + c * a) * m^2 * (∏ i ∈ C, e i) := by
  let T := H.skeleton
  let C := taggedVertexChildren T q
  let ω := addressRankMeasure D T
  let a := vertexCharge D T q
  let c := cdf D (T.level q)
  let B := currentChildBilinear T q e m
  let O := currentOldEnds old
  let N := currentRankEnds (D := D) T q rank
  let F := fun i => ∑ l, O l i
  let G := fun i => ∫ b, N b i ∂ω
  have sameChild (l : Fin k) : B (O l) (O l) = 0 := by
    unfold B currentChildBilinear
    rw [taggedCutPairs_sum]
    simp only [O,currentOldEnds,currentChildWeight,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add]
    unfold taggedDistinctChildSum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    dsimp only
    by_cases hI : onAncestry T i (T.terminal l)
    · have hJ : ¬ onAncestry T j (T.terminal l) := by
        intro hj'
        have he := taggedInCutPart_unique T q (taggedCutPartSet_some T q i |>.2 hi)
          (taggedCutPartSet_some T q j |>.2 (Finset.mem_of_mem_erase hj)) (a := (T.terminal l,1)) hI hj'
        exact (Finset.mem_erase.mp hj).1 (Option.some.inj he).symm
      rw [hOld j (Finset.mem_of_mem_erase hj) l hJ,mul_zero]
    · rw [hOld i hi l hI,mul_zero,zero_mul]
  have nInt (i : Option (Fin (H.vertices+1))) : Integrable (fun b => N b i) ω := by
    cases i with
    | some i => exact hRank i
    | none =>
      change Integrable (fun b => if choiceAddress D T b = (q,T.level q) then (1 : ℝ) else 0) ω
      let _ := Marked.finite_addressRankMeasure D T
      have hm := measurableSet_eq_fun (measurable_choiceAddress D T)
        (measurable_const (a := (q,T.level q)))
      refine Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1 ?_
      exact .of_forall fun b => by split_ifs <;> norm_num
  have hoo : (∑ l : Fin k, ∑ r : Fin k,
        if l ≠ r then B (O l) (O r) else 0) = B F F := by
    have point (l r : Fin k) : (if l ≠ r then B (O l) (O r) else 0) = B (O l) (O r) := by
      by_cases h : l = r
      · subst r
        simp [sameChild]
      · simp [h]
    calc
      _ = ∑ l : Fin k, ∑ r : Fin k, B (O l) (O r) := by simp only [point]
      _ = ∑ l : Fin k, B (O l) F :=
        Finset.sum_congr rfl fun l _ => sum_currentChildBilinear_right T q e m (O l) Finset.univ O
      _ = ∑ l : Fin k, B F (O l) :=
        Finset.sum_congr rfl fun l _ => currentChildBilinear_comm T q e m (O l) F
      _ = B F F := sum_currentChildBilinear_right T q e m F Finset.univ O
  have hon : (∑ l : Fin k, ∫ b, B (O l) (N b) ∂ω) = B F G := by
    calc
      _ = ∑ l : Fin k, B (O l) G :=
        Finset.sum_congr rfl fun l _ => integral_currentChildBilinear_right T q e m (O l) ω N nInt
      _ = ∑ l : Fin k, B G (O l) :=
        Finset.sum_congr rfl fun l _ => currentChildBilinear_comm T q e m (O l) G
      _ = B G F := sum_currentChildBilinear_right T q e m G Finset.univ O
      _ = B F G := currentChildBilinear_comm T q e m G F
  have hnn : (∫ b, ∫ d, B (N b) (N d) ∂ω ∂ω) = B G G := by
    calc
      _ = ∫ b, B (N b) G ∂ω :=
        integral_congr_ae (.of_forall fun b => integral_currentChildBilinear_right T q e m (N b) ω N nInt)
      _ = ∫ b, B G (N b) ∂ω :=
        integral_congr_ae (.of_forall fun b => currentChildBilinear_comm T q e m (N b) G)
      _ = B G G := integral_currentChildBilinear_right T q e m G ω N nInt
  have hsame : (∫ b, cdf D (choiceAddress D T b).2 *
        (if choiceAddress D T b = (q,T.level q) then m^2 * ∏ i ∈ C, e i else 0) ∂ω) =
      c * a * (m^2 * ∏ i ∈ C, e i) := by
    simp_rw [mul_ite,mul_zero]
    rw [taggedRankIntegral_at_vertex T q hatom]
    change a * (c * (m^2 * ∏ i ∈ C, e i)) = _
    ring
  have hd (i : Fin (H.vertices+1)) :
      F (some i) - G (some i) = singleSeparateEndpointScore (D := D) H old rank i := rfl
  have htop : F none - G none = -a := by
    change (∑ _ : Fin k, (0 : ℝ)) -
      (∫ b, if choiceAddress D T b = (q,T.level q) then (1 : ℝ) else 0 ∂ω) = -a
    rw [taggedRankIntegral_at_vertex T q hatom]
    simp [a]
  have hexpand :
      B (fun i => F i - G i) (fun i => F i - G i) =
        taggedChildPairSum C e (singleSeparateEndpointScore (D := D) H old rank)
          (singleSeparateEndpointScore (D := D) H old rank) -
        2 * a * m * (∑ i ∈ C, singleSeparateEndpointScore (D := D) H old rank i * ∏ j ∈ C.erase i, e j) +
        a^2 * (m^2 * ∏ i ∈ C, e i) := by
    unfold B currentChildBilinear
    simp only [taggedCutPairs_sum,currentChildWeight,htop,hd]
    have hpair :
        taggedDistinctChildSum C (fun i j =>
          (∏ l ∈ (C.erase i).erase j, e l) * singleSeparateEndpointScore (D := D) H old rank i *
            singleSeparateEndpointScore (D := D) H old rank j) =
        taggedChildPairSum C e (singleSeparateEndpointScore (D := D) H old rank)
          (singleSeparateEndpointScore (D := D) H old rank) := by
      unfold taggedDistinctChildSum taggedChildPairSum
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hmix (i : Fin (H.vertices+1)) :
        (m * ∏ j ∈ C.erase i, e j) * singleSeparateEndpointScore (D := D) H old rank i * (-a) +
          (m * ∏ j ∈ C.erase i, e j) * (-a) * singleSeparateEndpointScore (D := D) H old rank i =
        -(2*a*m) * (singleSeparateEndpointScore (D := D) H old rank i * ∏ j ∈ C.erase i, e j) := by ring
    change (m ^ 2 * ∏ i ∈ C, e i) * (-a) * (-a) + _ + _ = _
    rw [hpair]
    have hsum :
        (∑ i ∈ C, ((m * ∏ j ∈ C.erase i, e j) * singleSeparateEndpointScore (D := D) H old rank i * (-a) +
          (m * ∏ j ∈ C.erase i, e j) * (-a) * singleSeparateEndpointScore (D := D) H old rank i)) =
        -(2*a*m) * ∑ i ∈ C, singleSeparateEndpointScore (D := D) H old rank i * ∏ j ∈ C.erase i, e j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hmix i
    rw [hsum]
    ring
  intro C' a' c' f
  change ((∑ l : Fin k, ∑ r : Fin k, if l ≠ r then B (O l) (O r) else 0) -
      2 * (∑ l : Fin k, ∫ b, B (O l) (N b) ∂ω) +
      (∫ b, ∫ d, B (N b) (N d) ∂ω ∂ω) +
      (∫ b, cdf D (choiceAddress D T b).2 *
        (if choiceAddress D T b = (q,T.level q) then m^2 * ∏ i ∈ C, e i else 0) ∂ω)) = _
  change currentChildBilinear T q e m (fun i => F i - G i) (fun i => F i - G i) = _ at hexpand
  rw [hoo,hon,hnn,hsame,currentChildBilinear_sub T q e m,hexpand]
  change _ = taggedChildPairSum C e f f -
    2 * a * m * (∑ i ∈ C, f i * ∏ j ∈ C.erase i, e j) +
    (a^2 + c * a) * m^2 * (∏ i ∈ C, e i)
  ring

theorem singleSeparateCurrent_eq_childDerivatives {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1)
    (hatom : (freeMeasure D) {H.skeleton.level q} = 0)
    (m x : ℝ) (e : Fin (H.vertices+1) → ℝ → ℝ)
    (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (hOld : ∀ i ∈ taggedVertexChildren H.skeleton q, ∀ a,
      ¬ onAncestry H.skeleton i (H.skeleton.terminal a) → old i a = 0)
    (hRank : ∀ i, Integrable (rank i) (addressRankMeasure D H.skeleton))
    (he : ∀ i ∈ taggedVertexChildren H.skeleton q,
      HasDerivAt (e i) (singleSeparateEndpointScore (D := D) H old rank i -
        cdf D (H.skeleton.level q) * m * e i x) x) :
    oldAndCurrentIntegral (D := D) H
      (singleSeparateCurrentRead (D := D) H q (fun i => e i x) m old rank) =
        taggedChildPairSum (taggedVertexChildren H.skeleton q)
          (fun i => e i x) (fun i => deriv (e i) x) (fun i => deriv (e i) x) :=
  (singleSeparateCurrent_signedGrouping H q hatom (fun i => e i x) m old rank hOld hRank).trans
    (taggedChildPairSum_of_derivatives D H.skeleton q hq hatom m x e
      (singleSeparateEndpointScore (D := D) H old rank) he)

end SKUpper.Route
