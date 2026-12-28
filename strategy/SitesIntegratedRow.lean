module
public import WeakClock
public import SitesSquareLists
public import EnergyDetachedMajorant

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

open SKSharp.Moving

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
  {s t : Y → Level} {w J₀ T₀ J₁ T₁ P : ℝ} {m : ℕ}

variable {A B C E G L : ℝ} (hν : ∀ z, freeMeasure D {z} = 0)

def ordinaryRun (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level) :=
  (observedFour p).run (rowWeights D) 0 [4,5] (guardedThermalCharge D h ht)

include hν in
lemma ordinary_split (p : Level) :
    let F := guardedThermalCharge D clock hρ.1
    let U := prefixSixNameThermalCharge D clock hρ.1 p (fun _ => 1)
    ordinaryRun D clock hρ.1 p =
      (observedFour p).run (rowWeights D) p [4,5] U +
        ((observedFour p).choose (rowWeights D) 4 p
          (fun T => -(∫ z in Ioo 0 p, F (CompactTree.branchAt z 5 T) ∂freeMeasure D))) -
        ∫ z in Ioo 0 p, (observedFour p).choose (rowWeights D) 5 p
          (fun T => F (CompactTree.branchAt z 4 T)) ∂freeMeasure D := by
  intro F U
  unfold ordinaryRun
  rw [run_unweighted_split D clock hρ.1 hν,guard_prefix D hρ.1 clock]

include hN hν in
theorem ordinary_estimate
    (hE : Majorant χ (fun z => heatError D (ofTrial D hn hρ clock) (id : Fin 4 → Fin 4)
        (delta id) (starTree id (s z))) E) :
    Majorant χ (fun z => |SKUpper.longitudinal D (s z) -
      incidentVariance D/2 * ordinaryRun D clock hρ.1 (s z)|)
        (E + restorationFactor D.β * spinPrice n D.β * χ.real univ) := by
  have hp : 0 ≤ restorationFactor D.β * spinPrice n D.β := mul_nonneg (restorationFactor_nonneg _)
    (by unfold spinPrice; positivity)
  refine (hE.add ((mass_majorant χ).scale hp)).mono (.of_forall fun z => ?_)
  dsimp only [Pi.add_apply]
  rw [mul_one,← ofTrial_alpha D hn hN hρ clock,ordinary_split D hρ clock hν]
  exact four_prefix D hn hN hρ clock hν _

def weightedJ (D : Trial) (p q : Level) (w : ℝ) (m : ℕ) :=
  ∫ ω, pairProjection D p q w m ω * covarianceForm D p (Path.x D p ω) ω ∂law D

include hN hν in
theorem pair_estimate (hw : 0<w) (he : siteStep n w ≤ 1)
    (hE : Majorant χ (fun z => heatError D (ofTrial D hn hρ clock) firstFour
      (weightedDelta firstFour 4 5 (expectedSelfOverlap D (t z)) w m)
      (sideTree firstFour 4 5 (s z) (t z))) E)
    (hP : Majorant χ (fun z => replicaMoment D (t z) w m) P)
    (hA : Majorant χ (fun z => detachedPrice D (min (s z) (t z)) (t z) (s z) w m) A)
    {F : Y → ℝ} (hF : ∀ᵐ z ∂χ, StemBudget D (s z) (t z) w m (F z)) (hB : Majorant χ F B) :
    Majorant χ (fun z => |weightedJ D (s z) (t z) w m -
      incidentVariance D/2 * prefixRun D clock hρ.1 (s z) (t z) w m|)
        (E + restorationFactor D.β * (weightPrice n D.β w m * (χ.real univ + P)) +
          2*incidentVariance D * (2*(864*A + 16*B))) := by
  have ha : 0 ≤ 2*incidentVariance D := by
    rw [← ofTrial_alpha D hn hN hρ clock]
    exact mul_nonneg (by norm_num) (ofTrial D hn hρ clock).alpha_pos.le
  have hs := (((mass_majorant χ).add hP).scale (weightPrice_nonneg (n:=n) D.β hw m)).scale
    (restorationFactor_nonneg D.β)
  have hm := (((hA.scale (by norm_num : (0:ℝ)≤864)).add (hB.scale (by norm_num : (0:ℝ)≤16))).scale
    (by norm_num : (0:ℝ)≤2)).scale ha
  refine ((hE.add hs).add hm).mono ?_
  filter_upwards [hF] with z hz
  dsimp only [Pi.add_apply]
  rw [← ofTrial_alpha D hn hN hρ clock]
  exact six_prefix D hn hN hρ clock hν firstFour_inj (by decide : (4:Fin 6) ≠ 5)
    firstFour_four firstFour_five (six_names ..) hw he m hz

end
end SKSharp.Heat.Sites
