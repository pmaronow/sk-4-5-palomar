module
public import HeatCubicEndpointFamily
public import PlacementMask

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

variable {X : Type}

def patchTimes (I : Finset ClockLevel) (σ τ : Times) : Times :=
  fun q => if q∈I then τ q else σ q

theorem patchTimes_of_mem (I : Finset ClockLevel) (σ τ : Times) {q : ClockLevel} (hq : q∈I) :
    patchTimes I σ τ q=τ q := ite_eq_left hq

theorem patchTimes_of_nmem (I : Finset ClockLevel) (σ τ : Times) {q : ClockLevel} (hq : q∉I) :
    patchTimes I σ τ q=σ q := ite_eq_right hq

theorem patchTimes_update (I : Finset ClockLevel) (σ τ : Times) {q : ClockLevel}
    (hq : q∉I) (z : ClockLevel) :
    patchTimes I (Function.update σ q z) τ=Function.update (patchTimes I σ τ) q z := by
  funext p
  by_cases hp : p=q
  · subst p
    rw [patchTimes_of_nmem _ _ _ hq,Function.update_self,Function.update_self]
  rw [Function.update_of_ne hp]
  by_cases h : p∈I
  · rw [patchTimes_of_mem _ _ _ h,patchTimes_of_mem _ _ _ h]
  · rw [patchTimes_of_nmem _ _ _ h,patchTimes_of_nmem _ _ _ h,Function.update_of_ne hp]

theorem measurable_patchTimes (I : Finset ClockLevel) :
    Measurable (fun z : Times×Times => patchTimes I z.1 z.2) := by
  apply Measurable.of_eval
  intro q
  by_cases hq : q∈I
  · simp_rw [patchTimes_of_mem _ _ _ hq]
    exact (measurable_pi_apply q).comp measurable_snd
  · simp_rw [patchTimes_of_nmem _ _ _ hq]
    exact (measurable_pi_apply q).comp measurable_fst

theorem integrateSlots_patch (ν : Measure ClockLevel) (F : Times→ℝ) (l : List ClockLevel)
    (I : Finset ClockLevel) (hl : ∀ q∈l,q∉I) (σ τ : Times) :
    integrateSlots ν (fun σ => F (patchTimes I σ τ)) l σ =
      integrateSlots ν F l (patchTimes I σ τ) := by
  induction l generalizing σ with
  | nil => rfl
  | cons q l ih =>
    simp only [integrateSlots]
    apply integral_congr_ae (.of_forall fun z => ?_)
    rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
      patchTimes_update I σ τ (hl q List.mem_cons_self)]

mutual
  theorem measurableSet_strictAt (a : ClockLevel) (T : CompactTree X) :
      MeasurableSet {σ : Times | StrictAt (σ a) (T.retimeClocks σ)} := by
    cases T with
    | leaf M => simp only [CompactTree.retimeClocks,strict_leaf,Set.ofPred_true,MeasurableSet.univ]
    | fork p cs =>
      simp only [CompactTree.retimeClocks,strict_fork,Set.ofPred_and]
      exact (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply p)).inter
        (measurableSet_orderedForest p cs)
  termination_by structural T

  theorem measurableSet_orderedForest (a : ClockLevel) (cs : CompactForest X) :
      MeasurableSet {σ : Times | orderedForest (σ a) (cs.retimeClocks σ)} := by
    cases cs with
    | nil => simp only [CompactForest.retimeClocks,orderedForest,Set.ofPred_true,MeasurableSet.univ]
    | cons t cs =>
      simp only [CompactForest.retimeClocks,ordered_cons,Set.ofPred_and]
      exact (measurableSet_strictAt a t).inter (measurableSet_orderedForest a cs)
  termination_by structural cs
end

theorem freeSlots_disjoint {a : ClockLevel} {T : CompactTree X} {l : List (X×ClockLevel)}
    (hU : Unused a T l) {R : Route X} (hr : R∈routes a l T) {q : ClockLevel} (hq : q∈R.freeSlots) :
    q∉insert a T.forkNodes := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hr).subset hq)
  simp only [Finset.mem_insert,not_or]
  exact hU.2 z hz

theorem near_slot_outside_single {I : Finset ClockLevel} {L : List ClockLevel} (σ : Times)
    {p : ClockLevel} (hL : ∀ q∈L,q∉I) (hp : p∈I)
    {x s r : ℝ} (hx : x∉nearAnySlot L σ s r) (τ : Times)
    (hτ : ∀ q∉I,τ q=σ q) (z : ClockLevel)
    (hp₀ : |(τ p:ℝ)-(x+s)|≤r) (hp₁ : |(z:ℝ)-(x+s)|≤r)
    {q : ClockLevel} (hq : q∈L) :
    Outside I τ (Function.update τ p z) q := by
  have hn := hL q hq
  have hpq : q≠p := fun e => hn (e ▸ hp)
  have he : (Function.update τ p z) q=τ q := Function.update_of_ne hpq _ _
  refine ⟨he.symm,fun a ha => ?_⟩
  by_cases h : a=p
  · subst a
    rw [Function.update_self,he,hτ q hn]
    have hg : r < |(σ q:ℝ)-(x+s)| :=
      lt_of_not_ge (fun e => hx ⟨q,hq,e⟩)
    have hlow : (σ q:ℝ) < x+s-r ∨ x+s+r < (σ q:ℝ) := by
      rw [lt_abs] at hg
      rcases hg with h|h <;> [exact Or.inr (by linarith);exact Or.inl (by linarith)]
    obtain ⟨h00,h01⟩ := abs_le.mp hp₀
    obtain ⟨h10,h11⟩ := abs_le.mp hp₁
    rcases hlow with h|h
    · right; left
      exact ⟨by change (σ q:ℝ)<(τ p:ℝ); linarith,by change (σ q:ℝ)<(z:ℝ); linarith⟩
    · right; right
      exact ⟨by change (τ p:ℝ)<(σ q:ℝ); linarith,by change (z:ℝ)<(σ q:ℝ); linarith⟩
  exact Or.inl (Function.update_of_ne h _ _).symm

theorem near_slot_before_entire {I : Finset ClockLevel} {L : List ClockLevel} (σ : Times)
    {p : ClockLevel} (hL : ∀ q∈L,q∉I) {x s h : ℝ} (hx : x∉nearAnySlot L σ s h)
    (τ : Times) (hτ : ∀ q∉I,τ q=σ q)
    (hOld : ∀ q∈I,|(τ q:ℝ)-(x+s)|≤h) (hp : p∈I)
    {q : ClockLevel} (hq : q∈L) (hqp : τ q<τ p) :
    ∀ r∈I, τ q<τ r := by
  intro r hr
  have hγ : (τ q:ℝ)<τ p := hqp
  have hNear : h < |(τ q:ℝ)-(x+s)| := by
    rw [hτ q (hL q hq)]
    exact lt_of_not_ge (fun e => hx ⟨q,hq,e⟩)
  rw [lt_abs] at hNear
  obtain ⟨h₀,h₁⟩ := abs_le.mp (hOld p hp)
  obtain ⟨h₂,h₃⟩ := abs_le.mp (hOld r hr)
  change (τ q:ℝ)<τ r
  rcases hNear with hh|hh <;> linarith

end
end SKSharp.Heat.Placement
