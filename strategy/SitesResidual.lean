module
public import WeakClock
public import SitesIntegratedRow
public import HeatThermalPrices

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

def heatRoot (D : Trial) (l : ℕ) (A B : ℝ) :=
  jointRemainderFactor (scalarSpeed D) 1 l * (Real.sqrt (jointRowMass 1 l * A) * Real.sqrt B)

def fourError (D : Trial) (n : ℕ) (T J m G : ℝ) :=
  heatRoot D 4 (4*(2*(T+J)+squareOffset n*m)) (20480000*unweightedPaid D G*m) +
    restorationFactor D.β * spinPrice n D.β * m

include hn hN hν in
theorem four_residual
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hdata : ∀ᵐ z ∂χ, s z ∈ freeSupport D ∧ replicaMoment D (s z) 1 8 ≤ G) :
    Majorant χ (fun z => |SKUpper.longitudinal D (s z) -
      incidentVariance D/2 * ordinaryRun D clock hρ.1 (s z)|)
      (fourError D n T₀ J₀ (χ.real univ) G) :=
  ordinary_estimate D hn hN hρ clock hν
    (four_heat_error D hn hN hρ clock hν G hdata (four_factor D hn hN hρ clock hT hJ))

def sixError (D : Trial) (n : ℕ) (b : Budget) (u mass T₀ J₀ T₁ J₁ R P G A B : ℝ) :=
  heatRoot D 6 (firstFactor n b.w (b.j+1) *
    (2*(T₀+J₀) + 2*(T₁+J₁) + squareOffset n*(mass+R))) (weightedThermalCharge D b u P G mass) +
    restorationFactor D.β * (weightPrice n D.β b.w (b.j+1) * (mass + R)) +
    2*incidentVariance D * (2*(864*A + 16*B))

include hn hN hν in
theorem six_residual {b : Budget} (d : b.Valid D χ t) (hw : 0 < b.w) (he : siteStep n b.w ≤ 1)
    {u : ℝ} (hu : 0 < u) (hs : Measurable s) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (s z))
    (hP : 0 ≤ P)
    (hdata : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ s z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*(b.j+1)) ≤ P ∧
      ∀ v ∈ ({t z,s z} : Finset Level), replicaMoment D v 1 8 ≤ G)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hV : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) b.w (b.j+1) ω * V D (s z) ω ∂law D) T₁)
    (hK : Majorant χ (fun z => weightedJ D (s z) (t z) b.w (b.j+1)) J₁)
    {R : ℝ} (hR : Majorant χ (fun z => replicaMoment D (t z) b.w (b.j+1)) R)
    (hA : Majorant χ (fun z => detachedPrice D (min (s z) (t z)) (t z) (s z) b.w (b.j+1)) A)
    {F : Y → ℝ} (hF : ∀ᵐ z ∂χ, StemBudget D (s z) (t z) b.w (b.j+1) (F z)) (hB : Majorant χ F B) :
    Majorant χ (fun z => |weightedJ D (s z) (t z) b.w (b.j+1) -
      incidentVariance D/2 * prefixRun D clock hρ.1 (s z) (t z) b.w (b.j+1)|)
      (sixError D n b u (χ.real univ) T₀ J₀ T₁ J₁ R P G A B) := by
  have hX := six_factor D hn hN hρ clock hw he hT hJ hV hK hR
  have hY := six_heat_error D hn hN hρ clock hν d hw hu hs hCut hP G hdata hX
  exact pair_estimate D hn hN hρ clock hν hw he hY hR hA hF hB

end
end SKSharp.Heat.Sites
