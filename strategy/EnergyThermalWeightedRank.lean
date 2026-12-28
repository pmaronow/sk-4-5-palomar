module
public import EnergyThermalWeightedSpanControl
public import EnergyDetachedMajorant
public import SitesRankAffine

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal Moving SKSharp.Path
set_option maxHeartbeats 870000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem actualWeightedRankResponse (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hAtom : ∀ v, freeMeasure D {v} = 0)
    {s t : X → Level} {c g : Level → ℝ} {K L : ℝ} (rank : RankTest D c g K L)
    (hBase : ∀ᵐ z ∂χ, g (t z)=0 ∧ g (s z)=0)
    {b : Budget} (d : b.Valid D χ t) (hw : 0 < b.w) (he : siteStep n b.w ≤ 1)
    {u : ℝ} (hu : 0 < u) (hs : Measurable s) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (s z))
    {P G T₀ J₀ T₁ R A S I : ℝ} (hP : 0 ≤ P) (hT₀ : 0 ≤ T₀) (hJ₀ : 0 ≤ J₀)
    (hT₁ : 0 ≤ T₁) (hR₀ : 0 ≤ R) (hS : 0 ≤ S) (hI₀ : 0 ≤ I)
    (hdata : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ s z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*(b.j+1)) ≤ P ∧
      ∀ v ∈ ({t z,s z} : Finset Level), replicaMoment D v 1 8 ≤ G)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂Path.law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hV : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) b.w (b.j+1) ω*V D (s z) ω ∂Path.law D) T₁)
    (hI : Majorant χ (fun z => weightedJ D (s z) (t z) b.w (b.j+1)) I)
    (hR : Majorant χ (fun z => replicaMoment D (t z) b.w (b.j+1)) R)
    (hA : Majorant χ (fun z => detachedPrice D (min (s z) (t z)) (t z) (s z) b.w (b.j+1)) A)
    (hStem : ∀ᵐ z ∂χ, StemBudget D (s z) (t z) b.w (b.j+1)
      (√(weightedJ D (s z) (t z) b.w (b.j+1))*S)) :
    let m := χ.real univ
    let Y := rankedThermalCharge D b u P G c m
    Majorant χ (fun z => |weightedJ D (s z) (t z) b.w (b.j+1)-
      incidentVariance D/2*prefixRun D clock ht.1 (s z) (t z) b.w (b.j+1)|)
      (rankPairError D n b L m T₀ J₀ T₁ R Y A+rankPairSlope D n b L m Y S*√I) := by
  intro m Y
  have hB := sqrt_uniformPrice_majorant hI (le_refl (a:=m)) hS (.of_forall fun _ => le_rfl)
  have hL : 0 ≤ L := (integral_nonneg rank.nonneg).trans rank.price
  have h := rank_six_local D hn hN ht clock hAtom rank hBase d hw he hu hs hCut hP hdata hT hJ hV hI hR hA hStem hB
  exact h.enlarge (rank_six_affine D n hw hL measureReal_nonneg hT₀ hJ₀ hT₁ hI₀ hR₀ Y A S)

end
end SKSharp.Energy
