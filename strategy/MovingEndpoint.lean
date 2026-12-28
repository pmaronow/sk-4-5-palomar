module
public import MovingVariationCost
public import MovingCost

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {T : Type*} [MeasurableSpace T] {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
  {χ : Measure T} [IsFiniteMeasure χ] {H : T → Point D → ℝ} {l r : T → Level}
  {Y : Level → Point D → ℝ} {Q : Level → ℝ} {C E R ε B : ℝ} {L : StieltjesFunction Level}

theorem Weight.toCost (h : Weight (law D) χ H C E) (hχ : χ.real univ ≤ 1) :
    Cost (law D) χ H (C+1) E := by
  have h₂ : Cost (law D) χ (fun z ω => H z ω^2) C E :=
    ⟨h.main,h.error,h.bounded.mono fun _ hh =>
      ⟨Power.boundedPow hh.1 2,.of_forall fun _ => sq_nonneg _⟩,h.fixed⟩
  have ha := h₂.add (Cost.one hχ)
  rw [add_zero] at ha
  refine ha.mono (h.bounded.mono fun z hh => ⟨hh.1,hh.2,?_⟩)
  filter_upwards with ω
  simpa only [one_mul,inv_one] using quadratic (show (0:ℝ)<1 by norm_num) (H z ω)

theorem Weight.pay_fixed (h : Weight (law D) χ H C E) (hχ : χ.real univ ≤ 1)
    {Z : Point D → ℝ} (hz : Delay.Mark (law D) Z 16)
    (hb : (∫ ω, Z ω ∂law D) ≤ B) (hr : 1 ≤ R) (hε : 0 < ε) :
    Majorant χ (fun z => ∫ ω, H z ω * Z ω ∂law D) (payment C E R B ε) := by
  have hc := h.toCost hχ
  have he := h.error
  have hb' := hz.nonneg.trans hb
  have hm := h.main
  refine (hc.fixed hz).enlarge ?_
  have h₁ := mul_le_mul (add_le_add le_rfl hr : C+1 ≤ C+R) hb hz.nonneg
    (add_nonneg hm (by linarith only [hr]))
  unfold payment
  linarith only [h₁,he,hε,mul_nonneg hc.main hz.nonneg]

def Endpoint (χ : Measure T) (l : T → Level) (R : ℝ) : Prop :=
  (∃ c, l = fun _ => c) ∨
  (Measurable l ∧ Delay.Marginal χ (fun z => (l z:ℝ)) R)

theorem Control.pay (d : Control (law D) ν Y Q) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hr : 1 ≤ R) (hε : 0 < ε) (hl : Endpoint χ l R) :
    Majorant χ (fun z => ∫ ω, H z ω*cut ν Y (Iic (l z)) ω^2 ∂law D)
      (payment C E R (∫ q, Q q ∂ν) ε) := by
  rcases hl with ⟨c,rfl⟩|⟨hm,hd⟩
  · exact h.pay_fixed hχ (d.cut_mark (Iic c)) (d.cut_energy _) hr hε
  exact d.endpoint h hd hm hε

end
end SKSharp.Moving
