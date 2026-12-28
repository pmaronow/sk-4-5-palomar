module
public import PlacementInnerSlots

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Moving

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s t : List ClockLevel}
    {Z : Type*} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {F : Z × Times → ℝ} {C K : ℝ}

theorem integrateSlots_inner_price (hν : ν.real univ≤1) (hF : Measurable F)
    (hC : 0≤C) (hB : ∀ z,‖F z‖≤C)
    (hs : s.Nodup) (ht : t.Nodup) (h : t ⊆ s) (σ : Times)
    (hP : ∀ τ, Majorant χ (fun x => |integrateSlots ν (fun γ => F (x,γ)) t τ|) K) :
    (∫ x, |integrateSlots ν (fun γ => F (x,γ)) s σ| ∂χ) ≤ K := by
  obtain ⟨l,hl⟩ := slots_perm hs ht h
  let G (z : Z × Times) := integrateSlots ν (fun γ => F (z.1,γ)) t z.2
  have e (x : Z) :
      integrateSlots ν (fun γ => F (x,γ)) s σ=integrateSlots ν (fun γ => G (x,γ)) l σ := by
    have hR : Regular (fun γ => F (x,γ)) :=
      ⟨hF.comp (measurable_const.prodMk measurable_id),C,hC,fun γ => hB (x,γ)⟩
    rw [integrateSlots_perm hR hl hs,integrateSlots_append]
  have hG : Measurable G := measurable_integrateSlots_family ν t F hF
  have hg (z : Z × Times) : ‖G z‖≤ν.real univ^t.length*C :=
    integrateSlots_norm_le ν t _ hC (fun γ => hB (z.1,γ)) _
  have hk (τ : Times) : ‖∫ x, |G (x,τ)| ∂χ‖≤K := by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact (hP τ).bound (.of_forall (fun _ => abs_nonneg _))
  have hK := (norm_nonneg _).trans (hk σ)
  simp_rw [e]
  refine (integrateSlots_abs_fubini (ν:=ν) χ l G hG (by positivity) hg σ).trans ?_
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((integrateSlots_norm_le ν l _ hK hk σ).trans (mul_le_of_le_one_left hK
      (pow_le_one₀ measureReal_nonneg hν))))

end
end SKSharp.Heat.Placement
