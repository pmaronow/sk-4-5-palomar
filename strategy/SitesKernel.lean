module
public import SitesInterior
public import EnergyDetachedSideAverage
public import ShortThermalPath

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (P : CompactForest FourNames) (H : PairSpin D → ℝ)

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]
  {Ω : Type} [MeasurableSpace Ω] {Γ : Type} [MeasurableSpace Γ] [Fintype Γ] [MeasurableSingletonClass Γ]
  (U₀ : Option Level) (t : Level)
open scoped InnerProductSpace ProbabilityTheory

def rawDraw (p : Level) : Kernel (Sample D) (Configuration D.N) :=
  (rawTerminalState D p).comap (vectorTrialObservation D p ∘ Prod.fst)
    ((vectorTrialObservation_measurable D p).comp measurable_fst)

lemma rawDraw_eq (p : Level) (ω : Sample D) : rawDraw D p ω = Path.draw D p ω := rfl

instance rawDraw_markov (p : Level) : IsMarkovKernel (rawDraw D p) := by
  constructor
  intro ω
  rw [rawDraw_eq]
  exact IsMarkovKernel.isProbabilityMeasure (κ := Path.draw D p) (show Path.Point D from ω)

def joined (K : Kernel Ω Λ) (R : Kernel Ω Γ) (F : Λ → Γ → ℝ) (z : Ω) :=
  ∫ u : Λ, (∫ v : Γ, F u v ∂(R z)) ∂(K z)

lemma joined_measurable (K : Kernel Ω Λ) (R : Kernel Ω Γ) [IsMarkovKernel K] [IsMarkovKernel R]
    (F : Λ → Γ → ℝ) : Measurable (joined K R F) := by
  let F' (u : Λ × Γ) := F u.1 u.2
  have he (z : Ω) : joined K R F z = ∫ u, F' u ∂(K ×ₖ R) z := by
    rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
    rfl
  rw [funext he]
  exact (measurable_of_finite F').stronglyMeasurable.integral_kernel.measurable

lemma joined_mem (K : Kernel Ω Λ) (R : Kernel Ω Γ) [IsMarkovKernel K] [IsMarkovKernel R]
    (F : Λ → Γ → ℝ) (ν : Measure Ω) [IsFiniteMeasure ν] : MemLp (joined K R F) ⊤ ν := by
  let F' (u : Λ × Γ) := F u.1 u.2
  have he (z : Ω) : joined K R F z = ∫ u, F' u ∂(K ×ₖ R) z := by
    rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
    rfl
  obtain ⟨C,_,hb⟩ := finite_bound F'
  rw [funext he]
  refine MemLp.of_bound (measurable_of_finite F').stronglyMeasurable.integral_kernel.aestronglyMeasurable C ?_
  filter_upwards with z
  apply le_trans (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact hb u))
  simp

lemma finite_kernel_mem (K : Kernel Ω Λ) [IsMarkovKernel K] (F : Λ → ℝ) (ν : Measure Ω) [IsFiniteMeasure ν] :
    MemLp (fun z => ∫ v, F v ∂K z) ⊤ ν := by
  obtain ⟨C,_,hb⟩ := finite_bound F
  refine MemLp.of_bound (measurable_of_finite F).stronglyMeasurable.integral_kernel.aestronglyMeasurable C ?_
  filter_upwards with z
  apply le_trans (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact hb u))
  simp

end
end SKSharp.Heat.Sites
