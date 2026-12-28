module
public import SidesUpper
public import SidesGrowth

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

def TwoBands (D : Trial) (χ : Measure T) (p t : T → Level) (n : ℕ) (R v K : ℝ) : Prop :=
  ∃ (m : ℕ) (s : Fin m → Set T), (m:ℝ) ≤ K ∧ (∀ i, MeasurableSet (s i)) ∧
    (∀ᵐ z ∂χ, ∃ i, z ∈ s i) ∧
    ∀ i, ∃ I J, Band D I n R v ∧ Band D J n R v ∧
      ∀ᵐ z ∂χ.restrict (s i), p z ∈ I ∧ t z ∈ J

variable {zeta : T → Level} {K : ℝ} {G : T → Point D → ℝ}

theorem TwoBands.trace (h : TwoBands D χ p zeta n (B*W) v K)
    (hρ : 0 < D.ρ) (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hw : 0 < W) (hv : 0 < v) (hB : 0 ≤ B) (hP : 0 ≤ pairPrice n B)
    (hg : ∀ᵐ z ∂χ, projected D (zeta z) W n (G z))
    (hn : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z)
    (hf : ∀ᵐ z ∂χ, F z ≤ᵐ[law D] fun ω => 1+G z ω) :
    Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
      (K * ((clockMass D.N D.β D.ρ*v^2)⁻¹ * (L*((1+pairPrice n B)*(8*(B*W)))))) := by
  obtain ⟨m,s,hK,hme,he,hb⟩ := h
  have ht := clockMass_pos D hρ
  have hl := hm.bound
  refine Majorant.enlarge (finite_cover (B := (clockMass D.N D.β D.ρ*v^2)⁻¹ *
    (L*((1+pairPrice n B)*(8*(B*W))))) hme ?_ he) ?_
  case refine_2 =>
    exact mul_le_mul_of_nonneg_right (by simpa using hK : (Fintype.card (Fin m):ℝ) ≤ K)
      (by positivity)
  intro i
  obtain ⟨I,J,hI,hJ,hs⟩ := hb i
  have hp : ∀ᵐ z ∂χ.restrict (s i), p z ∈ I := hs.mono fun _ hz => hz.1
  have hG : Dominated D (χ.restrict (s i)) G (pairPrice n B) := by
    apply hJ.dominate hw
    filter_upwards [hs,ae_restrict_of_ae hg] with z hz hz'
    exact ⟨zeta z,hz.2,hz'⟩
  exact hI.trace (marginal_restrict hm Measure.restrict_le_self) hp hv
    (((Dominated.const zero_le_one).add hG).mono (ae_restrict_of_ae hf)) (ae_restrict_of_ae hn)

end
end SKSharp.Sides
