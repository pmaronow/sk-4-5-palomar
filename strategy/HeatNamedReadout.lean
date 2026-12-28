module
public import HeatCompactMarks
public import HeatJoint

@[expose] public section

open Multiset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X S : Type}

mutual
  def occurs (x : X) (s : S) : (t : CompactShape X) → Outcome S t → Prop
    | .leaf A, z => x ∈ A ∧ s=z
    | .fork ts, z => occursForest x s ts z
  def occursForest (x : X) (s : S) : (ts : CompactForestShape X) → ForestOutcome S ts → Prop
    | .nil, _ => False
    | .cons t ts, z => occurs x s t z.1 ∨ occursForest x s ts z.2
end

mutual
  theorem occurs_mem (x : X) (s : S) : (t : CompactShape X) → (z : Outcome S t) →
      occurs x s t z → x ∈ shapeLabels t
    | .leaf _, _, h => h.1
    | .fork ts, z, h => occursForest_mem x s ts z h
  theorem occursForest_mem (x : X) (s : S) : (ts : CompactForestShape X) → (z : ForestOutcome S ts) →
      occursForest x s ts z → x ∈ forestShapeLabels ts
    | .nil, _, h => False.elim h
    | .cons t ts, z, h => Multiset.mem_add.mpr
        (h.imp (occurs_mem x s t z.1) (occursForest_mem x s ts z.2))
end

mutual
  theorem occurs_exists (x : X) : (t : CompactShape X) → (z : Outcome S t) →
      x ∈ shapeLabels t → ∃ s, occurs x s t z
    | .leaf _, z, h => ⟨z,h,rfl⟩
    | .fork ts, z, h => occursForest_exists x ts z h
  theorem occursForest_exists (x : X) : (ts : CompactForestShape X) → (z : ForestOutcome S ts) →
      x ∈ forestShapeLabels ts → ∃ s, occursForest x s ts z
    | .nil, _, h => (notMem_zero _ h).elim
    | .cons t ts, z, h => by
      rcases Multiset.mem_add.mp h with h|h
      · obtain ⟨s,hs⟩ := occurs_exists x t z.1 h
        exact ⟨s,Or.inl hs⟩
      · obtain ⟨s,hs⟩ := occursForest_exists x ts z.2 h
        exact ⟨s,Or.inr hs⟩
end

mutual
  theorem occurs_unique (x : X) (s s' : S) : (t : CompactShape X) → (z : Outcome S t) →
      (shapeLabels t).count x ≤ 1 → occurs x s t z → occurs x s' t z → s = s'
    | .leaf _, _, _, h, h' => h.2.trans h'.2.symm
    | .fork ts, z, hc, hs, hs' => occursForest_unique x s s' ts z hc hs hs'
  theorem occursForest_unique (x : X) (s s' : S) : (ts : CompactForestShape X) → (z : ForestOutcome S ts) →
      (forestShapeLabels ts).count x ≤ 1 → occursForest x s ts z → occursForest x s' ts z → s = s'
    | .nil, _, _, hs, _ => hs.elim
    | .cons t ts, z, hc, hs, hs' => by
      change (shapeLabels t + forestShapeLabels ts).count x ≤ 1 at hc
      rw [count_add] at hc
      rcases hs with h|h <;> rcases hs' with h'|h'
      · exact occurs_unique x s s' t z.1 (by omega) h h'
      · have h₁ := count_pos.mpr (occurs_mem x s t z.1 h)
        have h₂ := count_pos.mpr (occursForest_mem x s' ts z.2 h')
        omega
      · have h₁ := count_pos.mpr (occursForest_mem x s ts z.2 h)
        have h₂ := count_pos.mpr (occurs_mem x s' t z.1 h')
        omega
      · exact occursForest_unique x s s' ts z.2 (by omega) h h'
end

def readName [Inhabited S] (t : CompactShape X) (z : Outcome S t) (x : X) : S :=
  if h : ∃ s, occurs x s t z then Classical.choose h else default

theorem readName_of_occurs [Inhabited S] (t : CompactShape X) (z : Outcome S t) (x : X)
    (hc : (shapeLabels t).count x ≤ 1) {s : S} (hs : occurs x s t z) : readName t z x = s := by
  unfold readName
  let h : ∃ u, occurs x u t z := ⟨s,hs⟩
  rw [dite_eq_left h]
  exact occurs_unique x _ _ t z hc (Classical.choose_spec h) hs

abbrev readNames [Inhabited S] (M : Finset X) (t : CompactShape X) (z : Outcome S t) : Assignment S M :=
  fun x => readName t z x

private theorem prod_indicators (A : Multiset X) (P : X → Prop) :
    (A.map (fun x => if P x then (1:ℝ) else 0)).prod = if ∀ x ∈ A, P x then 1 else 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    rw [map_cons,prod_cons,ih]
    by_cases hx : P x <;> by_cases hA : ∀ y ∈ A, P y <;> simp [hx,hA]

def agrees (M : Finset X) (a : Assignment S M) (t : CompactShape X) (z : Outcome S t) : Prop :=
  ∀ x : M, ∀ s, occurs x.val s t z → s = a x

def agreesForest (M : Finset X) (a : Assignment S M) (ts : CompactForestShape X) (z : ForestOutcome S ts) : Prop :=
  ∀ x : M, ∀ s, occursForest x.val s ts z → s = a x

theorem agrees_readNames [Inhabited S] (M : Finset X) (a : Assignment S M) (t : CompactShape X)
    (z : Outcome S t) (hc : ∀ x ∈ M, (shapeLabels t).count x=1) :
    agrees M a t z ↔ a = readNames M t z := by
  constructor
  · intro h
    funext x
    have hx : x.val ∈ shapeLabels t := count_pos.mp (by rw [hc _ x.property]; omega)
    obtain ⟨s,hs⟩ := occurs_exists x.val t z hx
    exact (h x s hs).symm.trans (readName_of_occurs t z x.val (hc _ x.property).le hs).symm
  · rintro rfl x s hs
    exact (readName_of_occurs t z x.val (hc _ x.property).le hs).symm

private theorem agrees_leaf_iff (M : Finset X) (a : Assignment S M) (A : Multiset X) (s : S) :
    agrees M a (.leaf A) s ↔ ∀ x ∈ A, ∀ hx : x ∈ M, s = a ⟨x,hx⟩ := by
  constructor
  · intro h x hx hM
    exact h ⟨x,hM⟩ s ⟨hx,rfl⟩
  · intro h x z hz
    exact hz.2.trans (h x hz.1 x.property)

private theorem agrees_cons_iff (M : Finset X) (a : Assignment S M) (t : CompactShape X) (ts : CompactForestShape X)
    (z : ForestOutcome S (.cons t ts)) :
    agreesForest M a (.cons t ts) z ↔ agrees M a t z.1 ∧ agreesForest M a ts z.2 := by
  constructor
  · intro h
    exact ⟨fun x s hs => h x s (.inl hs),fun x s hs => h x s (.inr hs)⟩
  · exact fun h x s hs => hs.elim (h.1 x s) (h.2 x s)

mutual
  theorem indicator_tensor (M : Finset X) (a : Assignment S M) :
      (t : CompactShape X) → (z : Outcome S t) →
      tensor (indicatorObs (fun _ _ => 1) M a) t z = if agrees M a t z then 1 else 0
    | .leaf A, z => by
      change (A.map (fun x => indicatorObs (fun _ _ => 1) M a x z)).prod = _
      let P (x : X) : Prop := ∀ hx : x∈M, z=a ⟨x,hx⟩
      have he (x : X) : indicatorObs (fun _ _ => 1) M a x z =
          @ite ℝ (P x) (Classical.propDecidable (P x)) 1 0 := by
        by_cases h : x ∈ M
        · simp [indicatorObs,Cascade.stateIndicator,h,P]
        · simp [indicatorObs,h,P]
      rw [Multiset.map_congr rfl (fun x _ => he x)]
      have hP : (∀ x ∈ A, P x) ↔ agrees M a (.leaf A) z := (agrees_leaf_iff M a A z).symm
      have hprod := prod_indicators A P
      by_cases hp : ∀ x ∈ A, P x
      · rw [ite_eq_left (hP.mp hp)]
        simpa only [ite_eq_left hp] using hprod
      · rw [ite_eq_right (fun h => hp (hP.mpr h))]
        simpa only [ite_eq_right hp] using hprod
    | .fork ts, z => indicator_forestTensor M a ts z
  theorem indicator_forestTensor (M : Finset X) (a : Assignment S M) :
      (ts : CompactForestShape X) → (z : ForestOutcome S ts) →
      forestTensor (indicatorObs (fun _ _ => 1) M a) ts z = if agreesForest M a ts z then 1 else 0
    | .nil, _ => by simp [forestTensor,agreesForest,occursForest]
    | .cons t ts, z => by
      rw [forestTensor,indicator_tensor M a t z.1,indicator_forestTensor M a ts z.2,agrees_cons_iff]
      by_cases h : agrees M a t z.1 <;> by_cases h' : agreesForest M a ts z.2 <;> simp [h,h']
end

variable [Fintype S] [Inhabited S]

theorem sum_indicator_tensor (M : Finset X) (F : Assignment S M → ℝ) (t : CompactShape X) (z : Outcome S t)
    (hc : ∀ x ∈ M, (shapeLabels t).count x=1) :
    (∑ a, F a*tensor (indicatorObs (fun _ _ => 1) M a) t z) = F (readNames M t z) := by
  simp_rw [indicator_tensor,agrees_readNames M _ t z hc]
  simp [mul_ite]

theorem joint_integral (M : Finset X) (F : Assignment S M → ℝ) (t : CompactShape X)
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ : Measure (Outcome S t)) [IsFiniteMeasure μ]
    (hc : ∀ x ∈ M, (shapeLabels t).count x=1) :
    (∑ a, F a * ∫ z, tensor (indicatorObs (fun _ _ => 1) M a) t z ∂μ) =
      ∫ z, F (readNames M t z) ∂μ := by
  let _ := outcomeSingleton (S := S) t
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact integral_congr_ae (.of_forall fun z => sum_indicator_tensor M F t z hc)

end
end SKSharp.Heat.CompactShape
