module
public import PlacementOrder

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

def Route.multiplier (w : CompactWeights) (R : Route X) (σ : Times) :=
  (R.draws.map (Draw.coeff w σ)).prod

theorem Route.factor_eq (w : CompactWeights) (R : Route X) (σ : Times) :
    R.factor w σ = if R.allowed σ then R.multiplier w σ else 0 := by
  by_cases h : R.allowed σ
  · rw [ite_eq_left h]
    unfold factor multiplier
    exact congrArg List.prod (List.map_congr_left (fun d hd => ite_eq_left (h d hd)))
  rw [ite_eq_right h]
  unfold allowed at h
  push Not at h
  obtain ⟨d,hd,h₀⟩ := h
  exact List.prod_eq_zero (List.mem_map.mpr ⟨d,hd,ite_eq_right h₀⟩)

theorem panel_eq (w : CompactWeights) (f : CompactTree X → ℝ) (hR : R∈routes a l T) (σ : Times)
    (ho : StrictAt (σ a) (T.retimeClocks σ)) :
    R.panel w f σ = if StrictAt (σ a) (R.tree.retimeClocks σ) then
      R.multiplier w σ * f (R.tree.retimeClocks σ) else 0 := by
  unfold Route.panel
  rw [R.factor_eq,order_route σ hR,and_iff_right ho]
  by_cases h : R.allowed σ <;> simp [h]

omit [IsFiniteMeasure w.free] in
theorem Draw.coeff_norm (d : Draw) (hw : w.Bounded A M) (σ : Times) :
    ‖d.coeff w σ‖ ≤ 1+(1+(d.degree:ℝ))*A := by
  have hA := hw.b_nonneg
  cases d with
  | stay | birth =>
    simp only [coeff,degree,norm_neg,norm_one,Nat.cast_zero,add_zero,one_mul]
    linarith
  | join p k =>
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_natCast]
    have h := add_le_add (hw.left (σ p)) (mul_le_mul_of_nonneg_left (hw.right (σ p)) (Nat.cast_nonneg k))
    simp only [degree]
    linarith only [h]

theorem route_size (hR : R∈routes a l T) :
    R.tree.size ≤ T.size+2*l.length ∧ R.draws.length=l.length ∧
      ∀ d∈R.draws, d.degree ≤ T.size+2*l.length := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    simp
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    obtain ⟨h₁,h₂,h₃⟩ := ih hr
    have hs' := (step_bound T hs).size
    have hd := (step_bound T hs).degree
    simp only [Route.cons,List.length_cons,h₂,List.forall_mem_cons]
    exact ⟨by omega,trivial,by omega,fun d h => by have := h₃ d h; omega⟩

omit [IsFiniteMeasure w.free] in
theorem route_coeff_bound (hw : w.Bounded A M) (hR : R∈routes a l T) (σ : Times) :
    ‖R.multiplier w σ‖ ≤ (1+(1+((T.size+2*l.length:ℕ):ℝ))*A)^l.length := by
  obtain ⟨_,he,hd⟩ := route_size hR
  let K := T.size+2*l.length
  have hA := hw.b_nonneg
  unfold Route.multiplier
  change _ ≤ (1+(1+(K:ℝ))*A)^l.length
  rw [←he]
  clear hR he
  generalize R.draws = ds at hd ⊢
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
    refine mul_le_mul ((d.coeff_norm hw σ).trans ?_) (ih (fun j hj => hd j (List.mem_cons_of_mem _ hj)))
      (norm_nonneg _) (by positivity)
    have h : d.degree ≤ K := hd d (List.mem_cons_self ..)
    gcongr

end
end SKSharp.Heat.Placement
