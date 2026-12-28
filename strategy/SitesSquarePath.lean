module
public import WeakClock
public import SitesSquare
public import SitesFourPrefix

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

variable (a : Fin 4 → O) (T : CompactTree (Name O)) (H : (O → Configuration n) → ℝ)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)

def squareCost (D : Trial) (p : Level) (K : Path.Point D → ℝ) :=
  ∫ ω, K ω * (2*(V D p ω+covarianceForm D p (Path.x D p ω) ω)) ∂law D

theorem square_cost (hh : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    {K : Path.Point D → ℝ} (hK : MemLp K ⊤ (law D)) :
    squareCost D p K =
      2*((∫ ω, K ω * V D p ω ∂law D) +
        (∫ ω, K ω * covarianceForm D p (Path.x D p ω) ω ∂law D)) := by
  have hV := (hK.fun_mul (V_memLp_top D hh ht p)).integrable le_top
  have hJ := (hK.fun_mul (covarianceForm_mean_memLp_top D hh ht p)).integrable le_top
  rw [squareCost,← integral_add hV hJ,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun _ => by ring

theorem project_one (hh : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level) :
    projectedSidePair D p q (fun _ => 1) = fun _ => 1 := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hp : pathPairRead D q (fun _ => 1) = fun _ => 1 := by
    funext ω
    simp [pathPairRead]
  funext ω
  unfold projectedSidePair
  rw [hp]
  split_ifs
  · rw [condExp_const (pastLe hh ht p)]
  · rfl

include hN in
theorem star_square (ha : Function.Injective a) (p : Level) :
    original (ofTrial D hn hρ clock) D.profile.val (fun z => (delta a z)^2) (starTree a p) =
      squareCost D p (fun _ => 1) := by
  have hc : Casts D hN (fun z => (delta a z)^2) (fun z => (delta a z)^2) :=
    fun z => congrArg (· ^ 2) (delta_cast D hN a z)
  rw [original_named D hn hρ clock hN _ _ hc _ (star_ordered a p)]
  refine (star_test D hρ.1 p (fourNames a) (Sum.inl_injective.comp ha)
    (fun τ => (fourForkTest D τ)^2)).trans ?_
  rw [← integral_measure_completion (physicalLaw D) _ (conditionalFour_measurable D p _)]
  apply integral_congr_ae
  have hs : ∀ᵐ z ∂law D, conditionalFour D p (fun τ => (fourForkTest D τ)^2) z =
      2*(armTraceRead D p none none z + armLongitudinalRead D p none z) := fourForkSquare_conditional D hρ.1 p
  filter_upwards [hs] with z hz
  rw [hz,armTrace_old_eq,armLongitudinal_old_eq,one_mul]

variable [Fintype O]

theorem side_square (ha : Function.Injective a) (hxy : x ≠ y) (p q : Level)
    (hl : (sideTree a x y p q).labels = (emptyNames O).val)
    (G : Configuration (n+1) × Configuration (n+1) → ℝ) (K : PairSpin D → ℝ)
    (hc : ∀ t : PairSpin D, G (castConfiguration hN t.1,castConfiguration hN t.2) = K t) :
    original (ofTrial D hn hρ clock) D.profile.val
      (fun z => G (z x,z y)*(delta a z)^2) (sideTree a x y p q) =
      squareCost D p (projectedSidePair D p q K) := by
  have hcast : Casts D hN (fun z => G (z x,z y)*(delta a z)^2)
      (fun z => K (z x,z y)*(delta a z)^2) := by
    intro z
    dsimp only
    rw [delta_cast D hN a z]
    exact congrArg (· * (delta a z)^2) (hc (z x,z y))
  rw [trial_original D hn hρ clock hN _ _ hcast]
  have hd : (sideTree a x y p q).labels.Nodup := hl.symm ▸ (emptyNames O).nodup
  have hh : 2 ≤ D.N := by omega
  exact (chartSquare_namedEndpoint D hh hρ.1 (fourNames a) (Sum.inl_injective.comp ha)
    (Sum.inl_injective.ne hxy) p q K (emptyNames O) (active_original ∅ x)
    (active_original ∅ y) (fun i => active_original ∅ (a i)) hd (old_once hl)).trans
      (chartSquare_path D hh hρ.1 p q K)

end
end SKSharp.Heat.Sites
