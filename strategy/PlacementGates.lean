module
public import PlacementProduct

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

def Draw.Clean : Draw → Prop
  | .birth u a b => a ≠ u ∧ ∀ q∈b, q≠u
  | _ => True

def Draw.Allows (σ : Times) : Draw → Prop
  | .birth u a b => σ u ∈ domain σ a b
  | _ => True

def Draw.coeff (w : CompactWeights) (σ : Times) : Draw → ℝ
  | .stay => 1
  | .join p k => w.left (σ p) - (k:ℝ)*w.right (σ p)
  | .birth .. => -1

def Draw.gate (w : CompactWeights) (σ : Times) (d : Draw) : ℝ :=
  if d.Allows σ then d.coeff w σ else 0

theorem Draw.gate_update (w : CompactWeights) (d : Draw) (hu : u∉d.slots) (σ : Times) (r : ClockLevel) :
    d.gate w (Function.update σ u r) = d.gate w σ := by
  cases d with
  | stay => rfl
  | join p k =>
    have hp : p≠u := Ne.symm (by simpa only [slots,Finset.mem_singleton] using hu)
    simp only [gate,Allows,coeff,Function.update_of_ne hp]
    congr 1
  | birth v a b =>
    cases b with
    | none =>
      simp only [slots,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
      simp only [gate,Allows,coeff,domain,Function.update_of_ne (Ne.symm hu.1),Function.update_of_ne (Ne.symm hu.2)]
      congr 1
    | some b =>
      simp only [slots,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
      simp only [gate,Allows,coeff,domain,Function.update_of_ne (Ne.symm hu.1),
        Function.update_of_ne (Ne.symm hu.2.1),Function.update_of_ne (Ne.symm hu.2.2)]
      congr 1

theorem Draw.apply_gate (w : CompactWeights) (σ : Times) (F : Times → ℝ) {d : Draw} (hd : d.Clean) :
    d.apply w σ F = integrateSlots w.free (fun τ => d.gate w τ * F τ) d.fresh σ := by
  cases d with
  | stay => simp [apply,fresh,gate,Allows,coeff,integrateSlots]
  | join p k => simp [apply,fresh,gate,Allows,coeff,integrateSlots]
  | birth u a b =>
    obtain ⟨ha,hb⟩ := hd
    have hv (r : ClockLevel) : domain (Function.update σ u r) a b = domain σ a b := by
      cases b with
      | none => simp only [domain,Function.update_of_ne ha]
      | some p =>
        simp only [domain,Function.update_of_ne ha,Function.update_of_ne (hb p (Option.mem_some_iff.mpr rfl))]
    have hm : MeasurableSet (domain σ a b) := by cases b <;> simp [domain,measurableSet_Ioo,measurableSet_Ioc]
    simp only [apply,fresh,integrateSlots,gate,Allows,coeff,Function.update_self,hv]
    rw [← integral_indicator hm,←integral_neg]
    apply integral_congr_ae (.of_forall fun r => ?_)
    by_cases h : r∈domain σ a b <;> simp only [h,Set.indicator,ite_true,ite_false,neg_zero,zero_mul,neg_one_mul]

mutual
  theorem clean_step (x : X) (u a : ClockLevel) (T : CompactTree X) (hu : u ∉ insert a T.forkNodes)
      {s : Step (CompactTree X)} (hs : s∈steps x u a T) : s.draw.Clean := by
    cases T with
    | leaf A =>
      have h : a≠u := Ne.symm ((not_congr Finset.mem_insert |>.trans not_or).mp hu).1
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Draw.Clean,h]
    | fork p cs =>
      simp only [forkNodes,Finset.mem_insert,not_or] at hu
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · exact clean_forest x u p cs ((not_congr Finset.mem_insert |>.trans not_or).mpr hu.2) hd
      · trivial
      · exact ⟨Ne.symm hu.1,fun q hq => Option.mem_some.mp hq ▸ Ne.symm hu.2.1⟩
  termination_by structural T

  theorem clean_forest (x : X) (u a : ClockLevel) (cs : CompactForest X) (hu : u ∉ insert a (forestForkNodes cs))
      {s : Step (CompactForest X)} (hs : s∈forestSteps x u a cs) : s.draw.Clean := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestForkNodes,Finset.mem_insert,Finset.mem_union,not_or] at hu
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact clean_step x u a T ((not_congr Finset.mem_insert |>.trans not_or).mpr ⟨hu.1,hu.2.1⟩) hd
      · exact clean_forest (s := d) x u a cs ((not_congr Finset.mem_insert |>.trans not_or).mpr ⟨hu.1,hu.2.2⟩) hd
  termination_by structural cs
end

end
end SKSharp.Heat.Placement
