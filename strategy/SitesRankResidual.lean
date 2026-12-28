module
public import WeakClock
public import SitesAffine
public import HeatRankChargeLists
public import HeatRankThermalLists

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

structure RankTest (D : Trial) (c g : Level → ℝ) (K L : ℝ) : Prop where
  cont : Continuous c
  eqn : ∀ u, c u=1+g u
  nonneg : ∀ u, 0≤g u
  last : g 1=0
  int : Integrable g (freeMeasure D)
  pos : 0≤K
  bound : ∀ q, ‖c q‖≤K
  price : (∫ q,g q ∂freeMeasure D)≤L

variable {c g : Level → ℝ} {K : ℝ}

theorem RankTest.one_le (h : RankTest D c g K L) (q : Level) : 1 ≤ c q :=
  (le_add_of_nonneg_right (h.nonneg q)).trans_eq (h.eqn q).symm

def rankRoot (D : Trial) (l : ℕ) (L A B : ℝ) :=
  jointRemainderFactor (scalarSpeed D) 1 l * (Real.sqrt (rankMassBudget L * A) * Real.sqrt B)

def rankFourError (D : Trial) (n : ℕ) (L T J mass Y : ℝ) :=
  rankRoot D 4 L (4*(2*(T+J)+squareOffset n*mass)) Y +
    restorationFactor D.β * spinPrice n D.β * mass

include hn hN hν in
theorem rank_four_residual (R : RankTest D c g K L) (hBase : ∀ᵐ z ∂χ, g (s z)=0)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hB : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (fun _ => 1) c
        (starTree (id : Fin 4 → Fin 4) (s z))) B) :
    Majorant χ (fun z => |SKUpper.longitudinal D (s z) -
      incidentVariance D/2 * ordinaryRun D clock hρ.1 (s z)|)
      (rankFourError D n L T₀ J₀ (χ.real univ) B) :=
  ordinary_estimate D hn hN hρ clock hν
    (four_rank_heat_error D hn hN hρ clock hν R.cont R.eqn R.nonneg R.last R.int R.pos
      R.bound R.price hBase (four_factor D hn hN hρ clock hT hJ) hB)

include hn hN hν in
theorem rank_four_local (R : RankTest D c g K L) (hBase : ∀ᵐ z ∂χ, g (s z)=0)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hdata : ∀ᵐ z ∂χ, s z ∈ freeSupport D ∧ replicaMoment D (s z) 1 8 ≤ G) :
    Majorant χ (fun z => |SKUpper.longitudinal D (s z) -
      incidentVariance D/2 * ordinaryRun D clock hρ.1 (s z)|)
      (rankFourError D n L T₀ J₀ (χ.real univ)
        (20480000*unweightedRankPaid D G (fun q => (c q)⁻¹)*χ.real univ)) :=
  rank_four_residual D hn hN hρ clock hν R hBase hT hJ
    (four_rank_heat_charge D hn hN hρ clock hν G R.cont (R.one_le D) hdata)
def rankSixError (D : Trial) (n : ℕ) (b : Budget) (L mass T₀ J₀ T₁ J₁ R Y A B : ℝ) :=
  rankRoot D 6 L (firstFactor n b.w (b.j+1) *
    (2*(T₀+J₀) + 2*(T₁+J₁) + squareOffset n*(mass+R))) Y +
    restorationFactor D.β * (weightPrice n D.β b.w (b.j+1) * (mass + R)) +
    2*incidentVariance D * (2*(864*A + 16*B))

include hn hN hν in
theorem rank_six_local (rank : RankTest D c g K L) (hBase : ∀ᵐ z ∂χ, g (t z)=0 ∧ g (s z)=0)
     {b : Budget} (d : b.Valid D χ t) (hw : 0 < b.w) (he : siteStep n b.w ≤ 1)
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
      (rankSixError D n b L (χ.real univ) T₀ J₀ T₁ J₁ R
        (rankedThermalCharge D b u P G c (χ.real univ)) A B) := by
  have hX := six_factor D hn hN hρ clock hw he hT hJ hV hK hR
  have hZ := six_rank_heat_charge D hn hN hρ clock hν d hw hu hs hCut hP G rank.cont (rank.one_le D) hdata
  have hY := six_rank_heat_error D hn hN hρ clock hν (w := b.w) (b.j+1) rank.cont rank.eqn
    rank.nonneg rank.last rank.int rank.pos rank.bound rank.price hBase hX hZ
  exact pair_estimate D hn hN hρ clock hν hw he hY hR hA hF hB

end
end SKSharp.Heat.Sites
