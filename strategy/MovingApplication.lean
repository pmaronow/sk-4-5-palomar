module
public import MovingTotal
public import MovingNormPair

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

theorem Control.envelope_cost (d : Control (law D) ν Y Q) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hR : 1 ≤ R)
    (hε : 0 < ε) (hl : Endpoint χ l R) (hr : Endpoint χ r R) :
    NormCost (law D) χ H (fun z => total ν L Y (l z) (r z))
      (24 * payment C E R (∫ q, Q q ∂ν) ε) :=
  ⟨h.bounded.mono fun _ hh => ⟨hh.1,hh.2,d.total_mem hL _ _⟩,d.total_cost h hχ hL hR hε hl hr⟩

def later (ν : Measure Level) (Y : Level → Point D → ℝ) (a : Level → ℝ)
    (x y : Level) (ω : Point D) := ∫ q in Ioc x y, a q * Y q ω ∂ν

omit [IsFiniteMeasure ν] in
theorem later_meas [SFinite ν] (d : Control (law D) ν Y Q)
    {a : Level → ℝ} (h : Change L B a) (x y : Level) : Measurable (later ν Y a x y) :=
  (((h.measurable.comp measurable_fst).mul d.measurable).stronglyMeasurable.integral_prod_left'
    (μ := ν.restrict (Ioc x y))).measurable

theorem Control.later_cost (d : Control (law D) ν Y Q) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hR : 1 ≤ R)
    (hε : 0 < ε) (hl : Endpoint χ l R) (hr : Endpoint χ r R)
    (hlr : l ≤ᵐ[χ] r) {a : T → Level → ℝ} (ha : ∀ᵐ z ∂χ, Change L B (a z)) :
    NormCost (law D) χ H (fun z => later ν Y (a z) (l z) (r z))
      (B^2 * (24 * payment C E R (∫ q, Q q ∂ν) ε)) := by
  apply ((d.envelope_cost h hχ hL hR hε hl hr).scale B).mono
  filter_upwards [ha,hlr] with z hz h'
  refine ⟨(later_meas d hz _ _).aestronglyMeasurable,?_⟩
  filter_upwards with ω
  exact (hz.interval_bound h' (d.path_int ω)).trans (le_abs_self _)

omit [IsFiniteMeasure χ] in

theorem projected_difference {F : T → Point D → ℝ} (h : NormCost (law D) χ H F B)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p q : T → Level}
    (hk : ∀ᵐ z ∂χ, p z ≤ q z ∧ StronglyMeasurable[past D (p z)] (H z)) :
    NormCost (law D) χ H
      (fun z ω => (law D)[F z | past D (q z)] ω - (law D)[F z | past D (p z)] ω) (4*B) := by
  have h₁ := h.project (fun z => past D (p z)) (hk.mono fun _ h' => ⟨pastLe hN ht _,h'.2⟩)
  have h₂ := h.project (fun z => past D (q z))
    (hk.mono fun _ h' => ⟨pastLe hN ht _,h'.2.mono (pastMono D h'.1)⟩)
  exact (h₂.sub h₁).enlarge (le_of_eq (by ring))

end
end SKSharp.Moving
