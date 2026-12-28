module
public import SitesDetachedIntegral
public import SitesDetachedPrice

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

def detachedMean (D : Trial) (t q p : Level) (U : Option Level) (w : ℝ) (j : ℕ) :=
  ∫ ω, (Path.law D)[Path.sidePair D q w j|Path.past D t] ω *
    ⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D t ω)⟫_ℝ ∂Path.law D

def exteriorPayoff (D : Trial) (q : Level) (w g : ℝ) (j : ℕ) (r m d c e l k : X)
    (z : X → Configuration D.N) :=
  localPower D q w j (z l,z k) * selectedExteriorOverlap D (z e) g ((z r,z m),(z d,z c))

set_option maxHeartbeats 1000000 in
theorem detached_bound (hN : 2 ≤ D.N) (w g : ℝ) (j : ℕ) (r m d c e l k : X)
    (A R : CompactForest X)
    (htq : t ≤ q) (hu : ∀ u ∈ U₀, p ≤ u) (hlk : l ≠ k)
    (ho : ((sideFrame t R).plug (.fork p A)).forward 0)
    (hn : ((sideFrame t R).plug (.fork p A)).labels.Nodup)
    (hSide : ∀ x ∈ ({e,l,k} : Finset X), (forestShapeLabels (forestShapeOf R).1).count x = 1)
    (hTrim : A.trimKeep (fun x => x ∈ ({r,m,d,c} : Finset X)) = activeForest r m d c U₀)
    (hActive : ∀ x ∈ ({r,m,d,c} : Finset X), (forestShapeLabels (forestShapeOf A).1).count x = 1)
    (hPair : R.trimKeep (fun x => x ∈ ({l,k} : Finset X)) = delayedPairForest l k q ∨
      (t=q ∧ R.trimKeep (fun x => x ∈ ({l,k} : Finset X)) = two l k)) :
    |((sideFrame t R).plug (.fork p A)).namedEval (trialCompleted D ht) D.profile.val D.s
      (exteriorPayoff D q w g j r m d c e l k) -
        detachedMean D t q p U₀ w j| ≤ detachedPrice D t q p w j := by
  let E : Finset X := {e,l,k}
  let F (v : Assignment (Configuration D.N) E) :=
    localPower D q w j (v ⟨l,by simp [E]⟩,v ⟨k,by simp [E]⟩)
  have hm (x) (hx : x ∈ E) : x ∈ forestShapeLabels (forestShapeOf R).1 :=
    Multiset.count_pos.mp (by rw [hSide x hx]; exact Nat.zero_lt_one)
  have h := detachedNamed_decompose D ht t p R A r m d c U₀ E ⟨e,by simp [E]⟩ F g ho hn hm hTrim hActive
  let P := forestShapeOf R
  let K := trialPathForest D t P.1 P.2
  let u := forestReadName (Configuration D.N) P.1 e
  let H (v : ForestOutcome (Configuration D.N) P.1) :=
    localPower D q w j (forestReadName (Configuration D.N) P.1 l v,forestReadName (Configuration D.N) P.1 k v)
  let _ := forestOutcomeSingleton (S := Configuration D.N) P.1
  let _ : IsMarkovKernel K := trialPathForest_markov D t _ _
  have hR : R.forward t := ((clockOrdered_plug _ _ _).mp ho).2.1.1
  have he := hSide e (by simp)
  have hxy' : ∀ v ∈ ({l,k} : Finset X), (forestShapeLabels P.1).count v = 1 :=
    fun v hv => hSide v (Finset.mem_insert_of_mem hv)
  obtain ⟨hk,hs⟩ := detachedSide_receipts D hN ht htq R hR e l k hlk he hxy' hPair w j
  have hc : (∫ ω, detachedNamedCorrection D p U₀ K u H g ω ∂Path.law D) =
      detachedMean D t q p U₀ w j :=
    integral_congr_ae (detachedNamedCorrection_sidePair D hN ht htq U₀ hu R hR e l k hlk he hxy' hPair w j g)
  have heq : ((sideFrame t R).plug (.fork p A)).namedEval (trialCompleted D ht) D.profile.val D.s
      (exteriorPayoff D q w g j r m d c e l k) =
      (∫ ω, detachedPayoff D p U₀ K u H g ω ∂Path.law D) + detachedMean D t q p U₀ w j := by
    rw [← hc,← integral_detached]
    exact h
  rw [heq,add_sub_cancel_right]
  exact detached_price D ht U₀ t hN p q w j hu K u H hk hs g

end
end SKSharp.Heat.Sites
