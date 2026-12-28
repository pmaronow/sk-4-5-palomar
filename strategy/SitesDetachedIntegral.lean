module
public import SitesKernel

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

variable (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (W : Λ → ℝ)
  (g : ℝ)

abbrev pairedRaw (D : Trial) (p : Level) (U : Option Level) :=
  rawActiveArm D p U ×ₖ (rawDraw D p ×ₖ rawDraw D p)

lemma joined_detached (p : Level) :
    joined K (pairedRaw D p U₀) (fun v z => W v * selectedExteriorOverlap D (e v) g z) =
      fun ω : Sample D => detachedPayoff D p U₀ K e W g ω + detachedNamedCorrection D p U₀ K e W g ω := by
  funext ω
  let _ := rawActiveArm_markov D p U₀
  let B := fun v => ∫ z, selectedExteriorOverlap D (e v) g z
    ∂(rawActiveArm D p U₀ ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))
  simp only [joined,pairedRaw,Kernel.prod_apply,rawDraw_eq,integral_const_mul]
  change (∫ v, W v * B v ∂K ω) =
    (∫ v, (W v-(∫ u, W u ∂K ω))*B v ∂K ω) + (∫ u, W u ∂K ω)*(∫ v, B v ∂K ω)
  simp_rw [sub_mul]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,sub_add_cancel]

omit [Fintype Λ] [MeasurableSingletonClass Λ] [IsMarkovKernel K] in
lemma joined_correction (p : Level) :
    (fun ω : Sample D => detachedNamedCorrection D p U₀ K e W g ω) =
      fun ω => (∫ v, W v ∂K ω) * joined K (pairedRaw D p U₀)
        (fun v z => selectedExteriorOverlap D (e v) g z) ω := by
  let _ := rawActiveArm_markov D p U₀
  simp only [joined,pairedRaw,Kernel.prod_apply,rawDraw_eq]
  rfl

theorem integral_detached (p : Level) :
    (∫ ω, detachedPayoff D p U₀ K e W g ω + detachedNamedCorrection D p U₀ K e W g ω ∂physicalLaw D) =
      (∫ ω, detachedPayoff D p U₀ K e W g ω ∂Path.law D) +
        ∫ ω, detachedNamedCorrection D p U₀ K e W g ω ∂Path.law D := by
  let _ := rawActiveArm_markov D p U₀
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hsum := joined_measurable K (pairedRaw D p U₀) (fun v z => W v * selectedExteriorOverlap D (e v) g z)
  have hboth := joined_mem K (pairedRaw D p U₀) (fun v z => W v * selectedExteriorOverlap D (e v) g z)
    (physicalLaw D)
  rw [joined_detached] at hsum hboth
  have hm : Measurable (fun ω : Sample D => detachedNamedCorrection D p U₀ K e W g ω) := by
    rw [joined_correction]
    exact (measurable_of_finite W).stronglyMeasurable.integral_kernel.measurable.mul
      (joined_measurable _ _ _)
  have hi : MemLp (fun ω : Sample D => detachedNamedCorrection D p U₀ K e W g ω) ⊤ (physicalLaw D) := by
    rw [joined_correction]
    exact (finite_kernel_mem K W _).fun_mul (joined_mem _ _ _ _)
  have hsub : (fun ω : Sample D => detachedPayoff D p U₀ K e W g ω) =
      (fun ω => detachedPayoff D p U₀ K e W g ω + detachedNamedCorrection D p U₀ K e W g ω) -
        (fun ω => detachedNamedCorrection D p U₀ K e W g ω) := by
    funext z; exact (add_sub_cancel_right ..).symm
  have hp : MemLp (fun ω : Sample D => detachedPayoff D p U₀ K e W g ω) ⊤ (physicalLaw D) := by
    rw [hsub]
    exact hboth.sub hi
  have hpm : Measurable (fun ω : Sample D => detachedPayoff D p U₀ K e W g ω) := by
    rw [hsub]; exact hsum.sub hm
  symm
  exact (congrArg₂ (· + ·) (Thermal.integralCompletion _ hpm) (Thermal.integralCompletion _ hm)).trans
    (integral_add (hp.integrable le_top) (hi.integrable le_top)).symm

end
end SKSharp.Heat.Sites
