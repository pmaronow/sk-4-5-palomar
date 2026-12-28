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

def detachedPrice (D : Trial) (t q p : Level) (w : ℝ) (j : ℕ) :=
  Real.sqrt (longitudinal D p) *
    Real.sqrt (∫ ω, pairArmTrace D t q p w j (fun _ => 1) ω ∂Path.law D)

lemma detachedPrice_nonneg (p q : Level) (w : ℝ) (j : ℕ) : 0 ≤ detachedPrice D t q p w j :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

include ht in
theorem detached_price (hN : 2 ≤ D.N) (p q : Level) (w : ℝ) (j : ℕ)
    (hu : ∀ u ∈ U₀, p ≤ u) (K : Kernel (Sample D) Λ) [IsMarkovKernel K]
    (e : Λ → Configuration D.N) (W : Λ → ℝ)
    (hk : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω)
    (hs : ∀ᵐ ω ∂Path.law D, (∫ v, W v ^ 2 ∂K ω) =
      (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t] ω) (g : ℝ) :
    |∫ ω, detachedPayoff D p U₀ K e W g ω ∂Path.law D| ≤ detachedPrice D t q p w j := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  obtain ⟨hi,hJ,he⟩ := covarianceForm_longitudinal D hN ht p
  have hv := pairArmTrace_bounded D hN ht t q p w j (fun _ => 1) (memLp_const _)
  have hc := detachedArm_contraction D ht t p K e W hk (rawArmMatrix D p U₀) (fun _ => 1)
    (rawArmMatrix_order D hN ht p U₀ hu)
  have h : ∀ᵐ ω ∂Path.law D, |detachedPayoff D p U₀ K e W g ω| ≤
      Real.sqrt (covarianceForm D p (Path.x D p ω) ω) * Real.sqrt (pairArmTrace D t q p w j (fun _ => 1) ω) := by
    filter_upwards [hc,hs,detachedPayoff_eq D hN ht t p U₀ hu K e W hk g] with ω ha hb hd
    rw [hd,pairArmTrace,← hb]
    rwa [one_mul] at ha
  have hj := integral_abs_le_sqrt_mul hi (hv.integrable le_top) hJ
    (pairArmTrace_nonneg D t q p w j _) h
  rw [he] at hj
  exact abs_integral_le_integral_abs.trans hj

end
end SKSharp.Heat.Sites
