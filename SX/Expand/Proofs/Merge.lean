module
public import SX.Expand.Statements.Stamps

namespace SKSharp.Expand.Proofs

open MeasureTheory Filter
open scoped Classical

private theorem merge_expMerge_update (I : List SKSharp.Heat.ClockLevel)
    (σ τ : SKSharp.Heat.Placement.Times) (u r : SKSharp.Heat.ClockLevel) (hu : u ∈ I) :
    SKSharp.expMerge I σ (Function.update τ u r) =
      Function.update (SKSharp.expMerge I σ τ) u r := by
  funext p
  by_cases hp : p = u
  · subst p
    change (if u ∈ I then Function.update τ u r u else σ u) =
      Function.update (fun q => if q ∈ I then τ q else σ q) u r u
    simp only [Function.update_self, ite_eq_left hu]
  · have hpu : u ≠ p := Ne.symm hp
    change (if p ∈ I then Function.update τ u r p else σ p) =
      Function.update (fun q => if q ∈ I then τ q else σ q) u r p
    simp only [Function.update_of_ne hp]

private theorem merge_update_agree (u : SKSharp.Heat.ClockLevel)
    (us : List SKSharp.Heat.ClockLevel) (σ σ' : SKSharp.Heat.Placement.Times)
    (h : ∀ p, p ∉ u :: us → σ p = σ' p) (r : SKSharp.Heat.ClockLevel) :
    ∀ p, p ∉ us → Function.update σ u r p = Function.update σ' u r p := by
  intro p hp
  by_cases hpu : p = u
  · subst hpu
    simp
  · rw [Function.update_of_ne hpu, Function.update_of_ne hpu]
    exact h p (by simp [hpu, hp])

private theorem merge_agree_integrals (ν : MeasureTheory.Measure SKSharp.Heat.ClockLevel)
    (F : SKSharp.Heat.Placement.Times → ℝ) :
    ∀ (J : List SKSharp.Heat.ClockLevel) (σ σ' : SKSharp.Heat.Placement.Times),
      (∀ p, p ∉ J → σ p = σ' p) →
      SKSharp.Heat.Placement.integrateSlots ν F J σ =
        SKSharp.Heat.Placement.integrateSlots ν F J σ' := by
  intro J
  induction J with
  | nil =>
    intro σ σ' h
    have he : σ = σ' := funext fun p => h p (by simp)
    rw [he]
  | cons u us ih =>
    intro σ σ' h
    simp only [SKSharp.Heat.Placement.integrateSlots]
    have key : ∀ r : SKSharp.Heat.ClockLevel,
        SKSharp.Heat.Placement.integrateSlots ν F us (Function.update σ u r) =
          SKSharp.Heat.Placement.integrateSlots ν F us (Function.update σ' u r) :=
      fun r => ih (Function.update σ u r) (Function.update σ' u r)
        (merge_update_agree u us σ σ' h r)
    exact integral_congr_ae (Filter.Eventually.of_forall key)

private theorem merge_agree_slots (ν : MeasureTheory.Measure SKSharp.Heat.ClockLevel)
    (P : SKSharp.Heat.Placement.Times → Prop) :
    ∀ (J : List SKSharp.Heat.ClockLevel) (σ σ' : SKSharp.Heat.Placement.Times),
      (∀ p, p ∉ J → σ p = σ' p) →
      SKSharp.Heat.Placement.SlotsAE ν P J σ →
        SKSharp.Heat.Placement.SlotsAE ν P J σ' := by
  intro J
  induction J with
  | nil =>
    intro σ σ' h hP
    have he : σ = σ' := funext fun p => h p (by simp)
    subst he
    exact hP
  | cons u us ih =>
    intro σ σ' h hP
    change ∀ᵐ r ∂ν, SKSharp.Heat.Placement.SlotsAE ν P us (Function.update σ u r) at hP
    change ∀ᵐ r ∂ν, SKSharp.Heat.Placement.SlotsAE ν P us (Function.update σ' u r)
    exact hP.mono fun r hr =>
      ih (Function.update σ u r) (Function.update σ' u r)
        (merge_update_agree u us σ σ' h r) hr

private theorem merge_comp_integrals (ν : MeasureTheory.Measure SKSharp.Heat.ClockLevel)
    (F : SKSharp.Heat.Placement.Times → ℝ) (I : List SKSharp.Heat.ClockLevel)
    (σ : SKSharp.Heat.Placement.Times) :
    ∀ (J : List SKSharp.Heat.ClockLevel), (∀ u ∈ J, u ∈ I) →
      ∀ τ : SKSharp.Heat.Placement.Times,
      SKSharp.Heat.Placement.integrateSlots ν
          (fun τ' => F (SKSharp.expMerge I σ τ')) J τ =
        SKSharp.Heat.Placement.integrateSlots ν F J (SKSharp.expMerge I σ τ) := by
  intro J
  induction J with
  | nil =>
    intro _ τ
    rfl
  | cons u us ih =>
    intro hJ τ
    have hu : u ∈ I := hJ u (List.mem_cons_self ..)
    have ht : ∀ v ∈ us, v ∈ I := fun v hv => hJ v (List.mem_cons_of_mem _ hv)
    have key : ∀ r : SKSharp.Heat.ClockLevel,
        SKSharp.Heat.Placement.integrateSlots ν
            (fun τ' => F (SKSharp.expMerge I σ τ')) us (Function.update τ u r) =
          SKSharp.Heat.Placement.integrateSlots ν F us
            (Function.update (SKSharp.expMerge I σ τ) u r) := by
      intro r
      rw [ih ht (Function.update τ u r), merge_expMerge_update I σ τ u r hu]
    simp only [SKSharp.Heat.Placement.integrateSlots]
    exact integral_congr_ae (Filter.Eventually.of_forall key)

private theorem merge_comp_slots (ν : MeasureTheory.Measure SKSharp.Heat.ClockLevel)
    (P : SKSharp.Heat.Placement.Times → Prop) (I : List SKSharp.Heat.ClockLevel)
    (σ : SKSharp.Heat.Placement.Times) :
    ∀ (J : List SKSharp.Heat.ClockLevel), (∀ u ∈ J, u ∈ I) →
      ∀ τ : SKSharp.Heat.Placement.Times,
      SKSharp.Heat.Placement.SlotsAE ν P J (SKSharp.expMerge I σ τ) →
        SKSharp.Heat.Placement.SlotsAE ν
          (fun τ' => P (SKSharp.expMerge I σ τ')) J τ := by
  intro J
  induction J with
  | nil =>
    intro _ τ h
    exact h
  | cons u us ih =>
    intro hJ τ h
    have hu : u ∈ I := hJ u (List.mem_cons_self ..)
    have ht : ∀ v ∈ us, v ∈ I := fun v hv => hJ v (List.mem_cons_of_mem _ hv)
    change ∀ᵐ r ∂ν, SKSharp.Heat.Placement.SlotsAE ν P us
      (Function.update (SKSharp.expMerge I σ τ) u r) at h
    change ∀ᵐ r ∂ν, SKSharp.Heat.Placement.SlotsAE ν
      (fun τ' => P (SKSharp.expMerge I σ τ')) us (Function.update τ u r)
    filter_upwards [h] with r hr
    apply ih ht (Function.update τ u r)
    rw [merge_expMerge_update I σ τ u r hu]
    exact hr

public theorem Merge : SKSharp.ExpMergeStatement := by
  unfold SKSharp.ExpMergeStatement
  intro ν _ I σ
  refine ⟨fun F _ => ?_, fun P hP => ?_⟩
  · have h1 := merge_comp_integrals ν F I σ I (fun u hu => hu) id
    rw [h1]
    exact merge_agree_integrals ν F I σ (SKSharp.expMerge I σ id)
      (fun p hp => by
        change σ p = (if p ∈ I then id p else σ p)
        rw [ite_eq_right hp])
  · have hA := merge_agree_slots ν P I σ (SKSharp.expMerge I σ id)
      (fun p hp => by
        change σ p = (if p ∈ I then id p else σ p)
        rw [ite_eq_right hp]) hP
    exact merge_comp_slots ν P I σ I (fun u hu => hu) id hA

end SKSharp.Expand.Proofs
