module
public import SitesStemWeight
public import SpineStemPrice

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

open CompactTree
variable {k m l r d c v : Name O} {R : CompactForest (Name O)}

variable {b : Fin 4 → O} {i : ℕ} {ε : ℝ}
  (h : Oriented b i r m d k ε)

def mixedPrice (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) (B : ℝ) :=
  2 * (864*detachedPrice D (min p q) q p w j + 16*B)

lemma free_le : (freeMeasure D).real univ ≤ 1 := by
  linarith [freeMass D,D.floorRange.1]

include h in
theorem arm_budget [Fintype O] (hN : 2 ≤ D.N) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (w : ℝ) (j : ℕ) (p q : Level) (C : Level → ℝ) {B : ℝ}
    (hC : IntegrableOn C (Ioo 0 p) (freeMeasure D))
    (hB : (∫ z in Ioo 0 p, C z ∂freeMeasure D) ≤ B)
    (h1 : ∀ u : Option Level, (∀ z ∈ u, p ≤ z) → ∀ᵐ z ∂(freeMeasure D).restrict (Ioo 0 (min p q)),
      |frameTest D ht Q b i x y q w j (placed p b r m d u)
        ((frame (.inl x) (.inl y) p q).lb k z)| ≤ 16*C z)
    (h2 : ∀ u : Option Level, (∀ z ∈ u, p ≤ z) → ∀ᵐ z ∂(freeMeasure D).restrict (Ioo (min p q) p),
      |frameTest D ht Q b i x y q w j (placed p b r m d u)
        ((frame (.inl x) (.inl y) p q).onEdge k z)| ≤ 16*C z) :
    |crossArm (rowWeights D) p r m d (fourNames b 2) (fourNames b 1) k
      (frame (.inl x) (.inl y) p q) (test D ht Q b i x y q w j)| ≤ mixedPrice D p q w j B := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hw : (rowWeights D).left = (rowWeights D).right := CompactWeights.ofFree_agree _ _ hν
  unfold mixedPrice
  apply arm_price (freeMeasure D) (free_le D) p
  intro u hu
  have hD := departure_bound Q D ht u h hN hν hb hxy hx hy w j q hu
  have hi : IntegrableOn (fun z => 16*C z) (Ioo 0 p) (rowWeights D).free := hC.const_mul 16
  refine (exterior_price hw hν k p _ (min_le_left p q) _ _ _ hi hD (h1 u hu) (h2 u hu)).trans ?_
  rw [integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by norm_num))

end
end SKSharp.Heat.Sites
