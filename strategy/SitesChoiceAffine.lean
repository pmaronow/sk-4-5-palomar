module
public import WeakClock
public import SitesListSum

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Spine MarkedNames Cavity CompactRow SKSharp.Path SKSharp.Moving
variable (D : Trial) {O : Type} [Fintype O] {ι : Type*} [Fintype ι]
    {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
    {T : Y → CompactTree (Name O)} {a b : ι → O} {u : ι → Y → Level}
    {ℓ : ℕ} {J P W : ℝ}
variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ z, freeMeasure D {z} = 0)

open CompactTree ChoiceChart

theorem price_affine (ν : Measure ClockLevel) [IsFiniteMeasure ν] (E : Option ClockLevel → ℝ)
    (a b : ℝ) (h : Integrable (fun q => E (some q)) ν) :
    price ν (fun z => a*E z+b) = a*price ν E + b*(1+ν.real univ) := by
  unfold price
  rw [integral_add (h.const_mul a) (integrable_const b),integral_const_mul,integral_const,smul_eq_mul]
  ring

theorem price_affine_data (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (E : Option ClockLevel → Option ClockLevel → ℝ) (a b : ℝ)
    (h : ∀ z, Integrable (fun s => E z (some s)) ν)
    (h' : Integrable (fun z => price ν (E (some z))) ν) :
    let F (z s : Option ClockLevel) := a*E z s+b
    (∀ z, Integrable (fun s => F z (some s)) ν) ∧
      Integrable (fun z => price ν (F (some z))) ν ∧
      price ν (fun z => price ν (F z)) =
        a * price ν (fun z => price ν (E z)) + b*(1+ν.real univ)^2 := by
  intro F
  have hE (z : Option ClockLevel) : price ν (F z) = a*price ν (E z) + b*(1+ν.real univ) :=
    price_affine ν (E z) a b (h z)
  refine ⟨fun z => ((h z).const_mul a).add (integrable_const b),?_,?_⟩
  · simp_rw [hE]
    exact (h'.const_mul a).add (integrable_const _)
  · simp_rw [hE]
    rw [price_affine ν (fun z => price ν (E z)) _ _ h']
    ring

end
end SKSharp.Heat.Sites
