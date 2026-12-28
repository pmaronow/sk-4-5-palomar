module
public import HeatFarSelection

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

theorem slots_uniform (d : b.Valid D χ t) (hu : 0<u) (s : Finset Level) (q : Level) (j : ℕ) :
    ∃ g : Z → ℝ, Integrable g χ ∧ (∫ z, g z ∂χ)≤
        (insert 0 s).card * (2*farCost D b u j q) ∧
      ∀ᵐ z ∂χ, 0≤g z ∧ ∀ v : Option Level, (∀ k∈v, k∈s ∨ Moving.eligible b (t z) 0 k) →
        optionalMoment D d.localEstimates.ht b.w (b.j+1) j (t z) q v ≤ g z := by
  choose g hg hi hG using fun p => optional_uniform d hu p q j
  let S := insert (0:Level) s
  refine ⟨fun z => ∑ p∈S, g p z,integrable_finsetSum _ (fun p _ => hg p),?_,?_⟩
  · rw [integral_finsetSum _ (fun p _ => hg p)]
    exact (Finset.sum_le_sum fun p (_ : p∈S) => hi p).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  have hU := (Filter.eventually_all_finset S).mpr (fun p _ => hG p)
  filter_upwards [hU] with z hz
  have hpos p (hp : p∈S) := (hz p hp).1
  refine ⟨Finset.sum_nonneg hpos,fun v hv => ?_⟩
  have hP : ∃ p∈S, ∀ k∈v, Moving.eligible b (t z) p k := by
    cases v with
    | none => exact ⟨0,Finset.mem_insert_self ..,by simp⟩
    | some k =>
      rcases hv k (Option.mem_some_self k) with h|h
      · exact ⟨k,Finset.mem_insert_of_mem h,fun y hy => .inl (Option.mem_some.mp hy).symm⟩
      exact ⟨0,Finset.mem_insert_self ..,fun y hy => (Option.mem_some.mp hy) ▸ h⟩
  obtain ⟨p,hp,hk⟩ := hP
  exact ((hz p hp).2 v hk).trans (Finset.single_le_sum hpos hp)

theorem farCost_nonneg (d : b.Valid D χ t) (hu : 0<u) (q : Level) (j : ℕ) :
    0≤farCost D b u j q := by
  obtain ⟨_,_,hi,hg⟩ := optional_uniform d hu 0 q j
  have h := (integral_nonneg_of_ae (hg.mono fun _ h => h.1)).trans hi
  linarith

end
end SKSharp.Heat.Spine
