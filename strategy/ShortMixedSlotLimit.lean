module
public import PlacementCount
public import HeatCubicSlotFubini
public import HeatRankLimit

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

variable {X I : Type} {l : Filter I}
variable {ν : Measure ClockLevel}

set_option maxHeartbeats 1250000

def SlotsAE (ν : Measure ClockLevel) (P : Times → Prop) : List ClockLevel → Times → Prop
  | [], σ => P σ
  | u::us, σ => ∀ᵐ r ∂ν, SlotsAE ν P us (Function.update σ u r)

theorem SlotsAE.mono (us : List ClockLevel) (σ : Times) {P Q : Times → Prop}
    (hp : SlotsAE ν P us σ) (h : ∀ τ, P τ → Q τ) : SlotsAE ν Q us σ := by
  induction us generalizing σ with
  | nil => exact h σ hp
  | cons u us ih =>
    change ∀ᵐ r ∂ν, SlotsAE ν _ us (Function.update σ u r) at hp ⊢
    exact Filter.Eventually.mono hp (fun r hr => ih (Function.update σ u r) hr)

theorem SlotsAE.and (us : List ClockLevel) (σ : Times) {P Q : Times → Prop}
    (hp : SlotsAE ν P us σ) (hq : SlotsAE ν Q us σ) : SlotsAE ν (fun τ => P τ ∧ Q τ) us σ := by
  induction us generalizing σ with
  | nil => exact ⟨hp,hq⟩
  | cons u us ih =>
    change ∀ᵐ r ∂ν, SlotsAE ν _ us (Function.update σ u r) at hp hq ⊢
    exact hp.mp (hq.mono fun r hr hp' => ih (Function.update σ u r) hp' hr)

theorem SlotsAE.forall_list {Y : Type} (ks : List Y) (us : List ClockLevel) (σ : Times)
    (P : Times → Y → Prop) (h : ∀ k∈ks, SlotsAE ν (fun τ => P τ k) us σ) :
    SlotsAE ν (fun τ => ∀ k∈ks, P τ k) us σ := by
  induction ks with
  | nil =>
    clear h
    induction us generalizing σ with
    | nil => simp [SlotsAE]
    | cons u us ih => exact .of_forall fun r => ih (Function.update σ u r)
  | cons k ks ih =>
    exact (SlotsAE.and us σ (h k (List.mem_cons_self ..)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).mono us σ
      (fun τ he z hz => (List.mem_cons.mp hz).elim (fun hz => hz ▸ he.1) (he.2 z))

theorem SlotsAE.if_invariant (us : List ClockLevel) (σ : Times) (P : Times → Prop) (hP : P σ)
    (h : ∀ u∈us, ∀ τ r, P τ → P (Function.update τ u r)) :
    SlotsAE ν P us σ := by
  induction us generalizing σ with
  | nil => exact hP
  | cons u us ih =>
    exact .of_forall fun r => ih (Function.update σ u r) (h u (List.mem_cons_self ..) σ r hP)
      (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem ae_time_ne (hν : ∀ p,ν {p}=0) (q : ClockLevel) : ∀ᵐ r ∂ν, r≠q := by
  rw [ae_iff]
  exact (congrArg ν (show {r : ClockLevel | ¬r≠q}={q} from by ext r; simp)).trans (hν q)

theorem SlotsAE.avoid_fixed (hν : ∀ p,ν {p}=0) (us : List ClockLevel) (σ : Times)
    (u q : ClockLevel) (hu : u∈us) : SlotsAE ν (fun τ => τ u≠q) us σ := by
  induction us generalizing σ with
  | nil => cases hu
  | cons v us ih =>
    by_cases he : u∈us
    · exact .of_forall fun r => ih (Function.update σ v r) he
    · have hv : u=v := (List.mem_cons.mp hu).resolve_right he
      subst v
      refine (ae_time_ne hν q).mono fun r hr => SlotsAE.if_invariant us (Function.update σ u r) _ ?_ ?_
      · simpa only [Function.update_self] using hr
      · intro v hv τ t ht
        have hn : u≠v := fun hh => he (hh.symm ▸ hv)
        rwa [Function.update_of_ne hn]

theorem SlotsAE.avoid_pair (hν : ∀ p,ν {p}=0) (us : List ClockLevel) (σ : Times)
    (u v : ClockLevel) (huv : u≠v) (h : u∈us ∨ v∈us) :
    SlotsAE ν (fun τ => τ u≠τ v) us σ := by
  induction us generalizing σ with
  | nil => simp at h
  | cons w us ih =>
    by_cases hTail : u∈us ∨ v∈us
    · exact .of_forall fun r => ih (Function.update σ w r) hTail
    · push Not at hTail
      have hw : u=w ∨ v=w := h.elim (fun he => .inl ((List.mem_cons.mp he).resolve_right hTail.1))
        (fun he => .inr ((List.mem_cons.mp he).resolve_right hTail.2))
      refine (show ∀ᵐ r ∂ν, (Function.update σ w r) u≠(Function.update σ w r) v from ?_).mono ?_
      · rcases hw with rfl|rfl
        · filter_upwards [ae_time_ne hν (σ v)] with r hr
          simpa only [Function.update_self,Function.update_of_ne huv.symm] using hr
        · filter_upwards [ae_time_ne hν (σ u)] with r hr
          simpa only [Function.update_self,Function.update_of_ne huv] using hr.symm
      · intro r hr
        apply SlotsAE.if_invariant us (Function.update σ w r) _ hr
        intro z hz τ t ht
        have h₁ : u≠z := fun he => hTail.1 (he.symm ▸ hz)
        have h₂ : v≠z := fun he => hTail.2 (he.symm ▸ hz)
        simpa only [Function.update_of_ne h₁,Function.update_of_ne h₂] using ht

theorem tendsto_integrateSlots [l.IsCountablyGenerated] [IsFiniteMeasure ν] (us : List ClockLevel) (σ : Times) (F : I → Times → ℝ) (G : Times → ℝ)
    (C : ℝ) (hm : ∀ k, Measurable (F k)) (hb : ∀ k τ, ‖F k τ‖≤C)
    (h : SlotsAE ν (fun τ => Tendsto (fun k => F k τ) l (𝓝 (G τ))) us σ) :
    Tendsto (fun k => integrateSlots ν (F k) us σ) l (𝓝 (integrateSlots ν G us σ)) := by
  induction us generalizing σ with
  | nil => exact h
  | cons u us ih =>
    simp only [integrateSlots]
    let B := C*(ν.real univ)^us.length
    have hMeas (k : I) : AEStronglyMeasurable (fun r : ClockLevel =>
        integrateSlots ν (F k) us (Function.update σ u r)) ν := by
      have hReg : Regular (F k) := ⟨hm k,C,(norm_nonneg (F k σ)).trans (hb k σ),hb k⟩
      exact ((hReg.integrateSlots ν us).meas.comp (measurable_update σ)).aestronglyMeasurable
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (.of_forall hMeas) (.of_forall fun k => .of_forall fun r => by
        dsimp only [B]
        rw [mul_comm C]
        exact integrateSlots_norm_le ν us (F k) ((norm_nonneg _).trans (hb k σ)) (hb k) _)
      (integrable_const B)
    change ∀ᵐ r ∂ν, SlotsAE ν _ us (Function.update σ u r) at h
    exact Filter.Eventually.mono h fun r hr => ih (Function.update σ u r) hr

def Draw.Separated (σ : Times) : Draw → Prop
  | .birth u a none => σ u≠σ a ∧ σ u≠1
  | .birth u a (some b) => σ u≠σ a ∧ σ u≠σ b
  | _ => True

theorem Draw.gate_tendsto {w : CompactWeights} (d : Draw) (hL : Continuous w.left) (hR : Continuous w.right)
    (f : I → Times) (σ : Times) (hT : ∀ z, Tendsto (fun k => f k z) l (𝓝 (σ z)))
    (hsep : d.Separated σ) :
    Tendsto (fun k => d.gate w (f k)) l (𝓝 (d.gate w σ)) := by
  cases d with
  | stay => exact tendsto_const_nhds
  | join p d =>
    have he (τ : Times) : (Draw.join p d).gate w τ =
        w.left (τ p) - (d:ℝ)*w.right (τ p) := ite_eq_left trivial
    simp_rw [he]
    exact (hL.continuousAt.tendsto.comp (hT p)).sub
      (tendsto_const_nhds.mul (hR.continuousAt.tendsto.comp (hT p)))
  | birth u a b =>
    have hAllow : ∀ᶠ k in l, (Draw.birth u a b).Allows (f k) ↔ (Draw.birth u a b).Allows σ := by
      cases b with
      | none => exact Heat.eventually_mem_birthWindow true (hT a) tendsto_const_nhds (hT u) hsep.1 hsep.2
      | some b => exact Heat.eventually_mem_birthWindow false (hT a) (hT b) (hT u) hsep.1 hsep.2
    apply tendsto_const_nhds.congr'
    filter_upwards [hAllow] with k hk
    simp only [Draw.gate,Draw.coeff,hk]

theorem Route.factor_tendsto {w : CompactWeights} (R : Route X) (hL : Continuous w.left) (hR : Continuous w.right)
    (f : I → Times) (σ : Times) (hT : ∀ z, Tendsto (fun k => f k z) l (𝓝 (σ z)))
    (hsep : ∀ d∈R.draws, d.Separated σ) :
    Tendsto (fun k => R.factor w (f k)) l (𝓝 (R.factor w σ)) := by
  have h (ds : List Draw) (he : ∀ d∈ds, d.Separated σ) :
      Tendsto (fun k => (ds.map (Draw.gate w (f k))).prod) l (𝓝 (ds.map (Draw.gate w σ)).prod) := by
    induction ds with
    | nil => exact tendsto_const_nhds
    | cons d ds ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (d.gate_tendsto hL hR f σ hT (he d (List.mem_cons_self ..))).mul
        (ih (fun z hz => he z (List.mem_cons_of_mem _ hz)))
  exact h R.draws hsep

end
end SKSharp.Heat.Placement
