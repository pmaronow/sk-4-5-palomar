module
public import UQMixedComb

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

theorem exteriorDeparture_mem_outer {X : Type} (S : Spine X) (a : Level) (x : X) (hx : x ∈ S.labels) :
    exteriorDeparture a S x ∈ outerSlots S := by
  induction S generalizing a with
  | hole => simp [Spine.labels] at hx
  | fork q l S r ih =>
    unfold exteriorDeparture
    split_ifs with h
    · exact Multiset.mem_cons_self _ _
    · have hx' : x ∈ S.labels := by
        simp only [Spine.labels,Multiset.mem_add] at hx
        rcases hx with (hL|hS)|hR
        · exact (h (Or.inl hL)).elim
        · exact hS
        · exact (h (Or.inr hR)).elim
      exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inl (ih q hx')))))

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
  {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {a : Name O}
  {q p : Level} {a₀ b₀ : O} {bs : Observations (Name O)} {l₀ : List (Name O × Level)}
  {χ : Measure Z} [IsFiniteMeasure χ] {t : Z → Level} {Ξ : Z → Times}

omit [Fintype O] in
theorem exteriorDeparture_ne_active_split {A : CompactTree (Name O)} {x y : Name O}
    (hf : Frame R.tree p A x y S T) (ha : a ∈ S.labels) (hl : Inside T j s) :
    exteriorDeparture 0 S a ≠ internalTime (T s) j := by
  have hU := frame_slot hf hl
  have hA := exteriorDeparture_mem_outer S 0 a ha
  have hn := hf.levels
  rw [hf.plug,plug_slots,Multiset.nodup_add] at hn
  intro eq
  apply Multiset.disjoint_left.mp hn.2.2 (eq ▸ hA)
  apply (CompactTree.mem_windowForks _ _ _).mpr
  exact ⟨Set.mem_univ _,Finset.mem_insert_of_mem (indexed_node T s hU)⟩

theorem pairMovement_mixed_fresh_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (hν : ∀ q, freeMeasure D {q}=0) (Q : CompactRow n)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R ∈ routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hrs : r ≠ s) (he : OutsideOne S T i r a) (hl : Inside T j s)
    (hFree : exteriorDeparture 0 S a ∈ R.freeSlots)
    (g : Z → (O → Configuration D.N) → ℝ) (U : Finset O)
    {L K J v : ℝ} (hL : 0 ≤ L) (hg : ∀ x z, |g x z| ≤ L)
    (hgm : ∀ z, Measurable (fun x => g x z)) (hK : 0 ≤ K)
    (hBound : ∀ γ, |panelCoefficient D Q a₀ b₀ {i,j} R γ| ≤ K)
    (hTm : Measurable t) (hΞ : Measurable Ξ)
    (hPrior : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ PriorTest a₀ b₀ U (g x) ∧ t x ∈ cutoffBand v)
    (E : Level → ℝ) (hI : Integrable (fun z => √(E z)) (freeMeasure D))
    (hJ : (∫ z, √(E z) ∂freeMeasure D) ≤ J)
    (hEarly : ∀ᵐ x ∂χ, ∀ z ≤ Ξ x p,
      (∫ w, (terminalIncrement D (Ξ x p) (t x) w)^2 ∂Path.branchLaw D z) ≤ E z)
    (τ : Times) :
    (∫ x, |integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x))
        R.freeSlots (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) τ)| ∂χ) ≤
      (2*K*L*√(bandScoreEnergy D v))*J*χ.real univ := by
  let A := historyTree a₀ b₀ p bs
  let z := exteriorDeparture 0 S a
  let u := internalTime (T s) j
  let C := 2*K*L*√(bandScoreEnergy D v)
  have hC : 0 ≤ C := by unfold C; positivity
  have hJ₀ : 0 ≤ J := (integral_nonneg fun _ => Real.sqrt_nonneg _).trans hJ
  have hp : p ∈ A.forkNodes := history_pivot
  have hzp : p ≠ z := fun eq => freeSlots_disjoint H₀.fresh hR hFree
    (Finset.mem_insert_of_mem ((congrArg (fun y => y ∈ A.forkNodes) eq).mp hp))
  have hzu : z ≠ u := exteriorDeparture_ne_active_split hf he.exterior hl
  have hu : u ∈ R.freeSlots := hf.slot hR (frame_slot hf hl)
  have hSub : [z,u] ⊆ R.freeSlots := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact hFree
    · exact hu
  have hList : [z,u].Nodup := by simp [hzu]
  refine pairMovement_root_price D ht Q a₀ b₀ hL hg hgm H₀.fresh hR (H₀.route_top hR) i j p
    hTm hΞ hList hSub τ ?_
  intro σ
  refine ⟨fun _ => C*J,integrable_const _,?_,?_⟩
  · rw [integral_const,smul_eq_mul,mul_comm]
  filter_upwards [hPrior,hEarly] with x hx hE
  refine ⟨mul_nonneg hC hJ₀,?_⟩
  let γ (w : Level) := Function.update (rootPanelAt q A (Ξ x) σ) z w
  have hγp (w : Level) : γ w p = Ξ x p := by
    unfold γ
    rw [Function.update_of_ne hzp]
    exact panelAt_of_mem A _ _ hp
  have hγz (w : Level) : γ w z = w := Function.update_self ..
  let F (w : Level) := integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) [u] (γ w)
  change |∫ w,F w ∂freeMeasure D| ≤ C*J
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ w, C*√(E w) ∂freeMeasure D := by
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hI.const_mul C)
        (.of_forall fun w => ?_)
      have hqp := (hγp w).trans_le hx.1
      have hTest := hx.2.1.side D (H₀.exterior D hf hx.2.1 (γ w))
      have hEarlier (hq : γ w z ≤ γ w p) :
          (∫ v, (terminalIncrement D (γ w p) (t x) v)^2 ∂Path.branchLaw D (γ w z)) ≤ E w := by
        rw [hγz w,hγp w] at hq ⊢
        exact hE w hq
      have hR := pairMovement_mixed_slot_price D hN ht hν Q a₀ b₀ hf hp (γ w) hqp
        (g x) hTest hL (hg x) hrs he hl hK hBound hx.2.2 hEarlier
      exact hR.trans_eq (by unfold C; ring)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJ hC

end
end SKSharp.Heat.Sites
