module
public import HeatMarkedScalar

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativePaper Signed MarkedNames

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

omit [Fintype O] in
theorem jointValue_scale (obs : Name O → Configuration (n+1) → ℝ) (M : Finset (Name O))
    (F : Assignment (Configuration (n+1)) M → ℝ) (c q : ℝ) (t : P.MarkTree O) :
    P.jointValue obs M (fun a => c * F a) q t 0 = c*P.jointValue obs M F q t 0 := by
  unfold jointValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

omit [Fintype O] in
theorem jointValue_zero (obs : Name O → Configuration (n+1) → ℝ) (M : Finset (Name O))
    (q : ℝ) (t : P.MarkTree O) : P.jointValue obs M (fun _ => 0) q t 0 = 0 := by
  simp [jointValue]

theorem W_after_insert (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool)
    {A U : Cavity.Labels} (hU : U ⊆ A) {i : ℕ} (hi : i ∉ A) (t s : P.MarkTree O)
    (hgeom : ∀ j ∈ A, P.markHeight s j = P.markHeight t j) (q : ℝ) :
    P.W F L b (insert i A) (insert i U) s q =
      (P.alpha/2)*P.centeredJointTest (fun _ _ => 1) (active A) (P.markedJointTest F L b A U t)
        P.effectiveCenter q (mark i false) (mark i true) s 0 := by
  let x := mark (O := O) i false
  let y := mark (O := O) i true
  let M := active (O := O) A
  have hx : x ∉ insert y M := by
    have hxm : x ∉ M := fun h => hi ((active_mark A i false).mp h)
    have hxy : x ≠ y := mark_distinct i
    simp [hxm,hxy]
  have hy : y ∉ M := fun h => hi ((active_mark A i true).mp h)
  have hAi : active (O := O) (insert i A) = insert x (insert y M) := active_insert A i
  have hiU : i ∉ U := fun h => hi (hU h)
  rw [P.centeredJointTest_insert _ M _ P.effectiveCenter q hx hy s]
  change P.W F L b (insert i A) (insert i U) s q = (P.alpha/2)*
    (if P.markHeight s i = 0 then 0 else
      P.jointValue (fun _ _ => 1) (insert x (insert y M))
        (extendPairTest M (P.markedJointTest F L b A U t) (P.effectiveCenter (P.level (P.markHeight s i))) hx hy) q s 0)
  unfold W markedJointTest
  rw [hAi]
  by_cases hz : P.markHeight s i=0
  · simp only [ite_eq_left hz,mul_zero]
    have hzero : P.markedJointTestOn F L b (insert i A) (insert i U) s (insert x (insert y M)) = fun _ => 0 := by
      funext a
      unfold markedJointTestOn
      rw [P.restPart_insert F A t s _ hi hgeom]
      simp [restPair,hz]
    rw [hzero,P.jointValue_zero]
  · rw [ite_eq_right hz,← P.jointValue_scale]
    apply congrArg (fun G => P.jointValue (fun _ _ => 1) (insert x (insert y M)) G q s 0)
    funext a
    let ax := assignmentInsert (insert y M) hx a
    let ay := assignmentInsert M hy ax.2
    let zr (z : Name O) := restConfiguration (readAssignment a z)
    let zl (z : Name O) := readAssignment a z (Fin.last n)
    have hre (z : Name O) (h : z ∈ M) : readAssignment ay.2 z = readAssignment a z := by
      change readAssignment ((assignmentInsert M hy ((assignmentInsert (insert y M) hx a).2)).2) z = _
      rw [assignmentInsert_restrict,assignmentInsert_restrict]
      exact (read_restrict (fun _ h => Finset.mem_insert_of_mem h) (restrictAssignment _ a) h).trans
        (read_restrict (fun _ h => Finset.mem_insert_of_mem h) a (Finset.mem_insert_of_mem h))
    have hreX : readAssignment a x = ax.1 := read_mem a (Finset.mem_insert_self _ _)
    have hreY : readAssignment a y = ay.1 := by
      have hi : y ∈ insert y M := Finset.mem_insert_self _ _
      have hh := read_restrict (fun _ h => Finset.mem_insert_of_mem h) a hi
      rw [read_mem _ hi] at hh
      exact hh.symm
    have hr : P.restPart F A t zr = P.restPart F A t (fun z => restConfiguration (readAssignment ay.2 z)) :=
      P.restPart_congr F A t (fun z h => congrArg restConfiguration (hre z h).symm)
    have hl : lastPart L b U zl = lastPart L b U (fun z => readAssignment ay.2 z (Fin.last n)) :=
      lastPart_congr L b U (fun z h => congrArg (fun σ : Configuration (n+1) => σ (Fin.last n))
        (hre z (active_mono hU h)).symm)
    have her : P.restPair s i zr = (P.alpha/2)*
        (overlap n (restConfiguration ax.1) (restConfiguration ay.1)-P.effectiveCenter (P.level (P.markHeight s i))) := by
      unfold restPair
      rw [ite_eq_right hz]
      change _ * (overlap n (restConfiguration (readAssignment a x)) (restConfiguration (readAssignment a y)) - _) = _
      rw [hreX,hreY]
    have hel : lastPair i zl = lastProduct ax.1 ay.1 := by
      change Paper.spinSign (readAssignment a x (Fin.last n))*Paper.spinSign (readAssignment a y (Fin.last n)) = _
      rw [hreX,hreY]
      rfl
    change P.restPart F (insert i A) s zr * lastPart L b (insert i U) zl = _
    rw [P.restPart_insert F A t s zr hi hgeom,lastPart_insert L b U zl hiU,hr,hl,her,hel]
    change _ = P.alpha/2 * ((P.restPart F A t (fun z => restConfiguration (readAssignment ay.2 z)) *
      lastPart L b U (fun z => readAssignment ay.2 z (Fin.last n))) * lastProduct ax.1 ay.1 * _)
    ring

set_option maxHeartbeats 1200000 in
theorem W_heat (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (hn : 0 < n)
    (hα : P.alpha ≠ 0) (b : Bool) {A U : Cavity.Labels} {t : P.MarkTree O}
    (ht : valid P.rootIndex A t) (hU : U ⊆ A) {i : ℕ} (hi : i ∉ A) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (P.W F L b A U t)
      (many P.mass P.rootIndex (P.mass P.rootIndex) (marks i) t
        (fun s => P.W F L b (insert i A) (insert i U) s q)) (Icc 0 1) q := by
  have hx : mark (O := O) i false ∉ labels P.rootIndex t :=
    label_not_mem_of_valid ht (fun h => hi ((active_mark A i false).mp h))
  have hy : mark (O := O) i true ∉ labels P.rootIndex t :=
    label_not_mem_of_valid ht (fun h => hi ((active_mark A i true).mp h))
  let M := many P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O) i) t
  have hM : FiniteSum M := finite_many_pair P.mass (mark i false) (mark i true) _ _ _
  have hs : Supported M (fun B => let j := pairHeight (mark i false) (mark i true) P.rootIndex B
      j ≠ 0 → P.scalarRate*P.clock (P.level j) = P.fieldRate*P.level j+P.alpha*P.effectiveCenter (P.level j)) :=
    fun f g h => congrArg M (funext (fun B => h B (fun _ => P.effectiveCenter_eq hα _)))
  have hd := P.joint_derivative_centered (fun _ _ => 1) (active A) (P.markedJointTest F L b A U t)
    P.effectiveCenter (mark_distinct i) t hn hx hy hs 0 hq
  refine hd.congr_deriv ?_
  change (P.alpha/2)* M _ = M _
  rw [← hM.mul]
  apply choices_valid ht hi
  intro s h
  have he : ∀ j ∈ A, P.markHeight s j = P.markHeight t j :=
    fun j hj => pairHeight_preserved ht h.1 h.2 hj
  exact (P.W_after_insert F L b hU hi t s he q).symm

def finiteMarked (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hn : 0 < n) (hα : P.alpha ≠ 0) (t : P.MarkTree O) (ht : valid P.rootIndex ∅ t) :
    Cavity.Marked (P.MarkTree O) where
  K := Cavity.Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) marks
  base := t
  valid := fun A s => valid P.rootIndex A s
  m := P.scalarMoment L
  W := P.W F L
  start := ht
  next := fun _ _ hs _ hi => (choices_valid hs hi P.mass (P.mass P.rootIndex)).mono (fun _ h =>
    ⟨h.1,fun b _ hU => P.scalarMoment_preserved L hs hi h.1 h.2 b hU⟩)
  norm := fun _ _ hs => P.scalarMoment_norm L hs
  factor := fun _ _ hs b _ hu => P.W_factor F L b hs hu
  heat := fun _ _ hs b _ hu _ hi _ hq => P.W_heat F L hn hα b hs hu hi hq

end
end SKSharp.Heat.SKRow.Schedule
