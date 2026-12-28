module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Placement

private theorem store_apply_mem {L : List ClockLevel} {σ τ : Times} {t : ClockLevel}
    (h : t ∈ L) : moveStampStore L σ τ t = τ t := by
  simp [moveStampStore, h]

private theorem store_apply_not_mem {L : List ClockLevel} {σ τ : Times} {t : ClockLevel}
    (h : t ∉ L) : moveStampStore L σ τ t = σ t := by
  simp [moveStampStore, h]

private theorem store_update {L : List ClockLevel} {σ τ : Times} {u : ClockLevel}
    (hu : u ∈ L) (r : ClockLevel) :
    moveStampStore L σ (Function.update τ u r) =
      Function.update (moveStampStore L σ τ) u r := by
  funext t
  by_cases ht : t = u
  · subst ht
    simp [moveStampStore, hu]
  · simp [moveStampStore, Function.update_of_ne ht]

private theorem store_measurable (L : List ClockLevel) (σ : Times) :
    Measurable (moveStampStore L σ) := by
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases ht : t ∈ L
  · have h : (fun τ : Times => moveStampStore L σ τ t) = fun τ => τ t :=
      funext fun τ => store_apply_mem ht
    rw [h]
    exact measurable_pi_apply t
  · have h : (fun τ : Times => moveStampStore L σ τ t) = fun _ => σ t :=
      funext fun τ => store_apply_not_mem ht
    rw [h]
    exact measurable_const

private theorem integrate_congr_outside (ν : Measure ClockLevel) (F : Times → ℝ) :
    ∀ (l : List ClockLevel) (σ σ' : Times), (∀ t, t ∉ l → σ t = σ' t) →
      integrateSlots ν F l σ = integrateSlots ν F l σ' := by
  intro l
  induction l with
  | nil =>
    intro σ σ' h
    have hs : σ = σ' := funext fun t => h t (by simp)
    subst hs
    rfl
  | cons u us ih =>
    intro σ σ' h
    simp only [integrateSlots]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    apply ih
    intro t ht
    by_cases htu : t = u
    · simp [htu]
    · rw [Function.update_of_ne htu, Function.update_of_ne htu]
      exact h t (by simp [ht, htu])

private theorem slots_congr_outside (ν : Measure ClockLevel) (P : Times → Prop) :
    ∀ (l : List ClockLevel) (σ σ' : Times), (∀ t, t ∉ l → σ t = σ' t) →
      (SlotsAE ν P l σ ↔ SlotsAE ν P l σ') := by
  intro l
  induction l with
  | nil =>
    intro σ σ' h
    have hs : σ = σ' := funext fun t => h t (by simp)
    subst hs
    exact Iff.rfl
  | cons u us ih =>
    intro σ σ' h
    simp only [SlotsAE]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun r => ?_)
    apply ih
    intro t ht
    by_cases htu : t = u
    · simp [htu]
    · rw [Function.update_of_ne htu, Function.update_of_ne htu]
      exact h t (by simp [ht, htu])

private theorem integrate_store (ν : Measure ClockLevel) (F : Times → ℝ)
    (L : List ClockLevel) (σ : Times) :
    ∀ (l : List ClockLevel), (∀ u ∈ l, u ∈ L) → ∀ τ : Times,
      integrateSlots ν F l (moveStampStore L σ τ) =
        integrateSlots ν (fun τ' => F (moveStampStore L σ τ')) l τ := by
  intro l
  induction l with
  | nil =>
    intro _ τ
    rfl
  | cons u us ih =>
    intro hl τ
    simp only [integrateSlots]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← store_update (hl u (by simp)) r]
    exact ih (fun v hv => hl v (by simp [hv])) (Function.update τ u r)

private theorem slots_store (ν : Measure ClockLevel) (P : Times → Prop)
    (L : List ClockLevel) (σ : Times) :
    ∀ (l : List ClockLevel), (∀ u ∈ l, u ∈ L) → ∀ τ : Times,
      (SlotsAE ν P l (moveStampStore L σ τ) ↔
        SlotsAE ν (fun τ' => P (moveStampStore L σ τ')) l τ) := by
  intro l
  induction l with
  | nil =>
    intro _ τ
    exact Iff.rfl
  | cons u us ih =>
    intro hl τ
    simp only [SlotsAE]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun r => ?_)
    rw [← store_update (hl u (by simp)) r]
    exact ih (fun v hv => hl v (by simp [hv])) (Function.update τ u r)

public theorem StampMask : SKSharp.MoveStampMaskStatement := by
  intro ν _ L σ
  refine ⟨store_measurable L σ, fun F _ => ?_, fun P => ?_⟩
  · have h1 : integrateSlots ν F L σ = integrateSlots ν F L (moveStampStore L σ id) :=
      integrate_congr_outside ν F L σ _ (fun t ht => (store_apply_not_mem ht).symm)
    exact h1.trans (integrate_store ν F L σ L (fun u hu => hu) id)
  · have h1 : (SlotsAE ν P L σ ↔ SlotsAE ν P L (moveStampStore L σ id)) :=
      slots_congr_outside ν P L σ _ (fun t ht => (store_apply_not_mem ht).symm)
    exact h1.trans (slots_store ν P L σ L (fun u hu => hu) id)

end SKSharp.Move.Proofs
