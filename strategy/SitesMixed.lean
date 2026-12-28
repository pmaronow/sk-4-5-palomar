module
public import WeakClock
public import SitesStemBudget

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

def prefixRun (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p q : Level) (w : ℝ) (j : ℕ) :=
  (observedFour p).run (rowWeights D) p [4,5] (prefixSixNameThermalCharge D h ht p
    (rawSidePair D p q (localPower D q w j) ∘ standardSKMarkedCompression))

def armEstimate (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n) (b : Fin 4 → O) (i : ℕ)
    (x y : O) (p q : Level) (w : ℝ) (j : ℕ) (B : ℝ) : Prop :=
  ∀ {r m d k ε}, Oriented b i r m d k ε →
    |crossArm (rowWeights D) p r m d (fourNames b 2) (fourNames b 1) k
      (frame (.inl x) (.inl y) p q) (test D ht Q b i x y q w j)| ≤ mixedPrice D p q w j B

lemma crossed_le {w B : ℝ} {j : ℕ} (hA : armEstimate D ht Q b i x y p q w j B)
    (hM : (m = mark i false ∧ k = mark i true) ∨ (m = mark i true ∧ k = mark i false)) :
    |crossed (rowWeights D) m k (fourNames b) p (frame (.inl x) (.inl y) p q)
      (test D ht Q b i x y q w j)| ≤ 2*mixedPrice D p q w j B := by
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hA (ε := 1) ⟨.inl ⟨rfl,rfl,rfl⟩,hM⟩)
    (hA (ε := -1) ⟨.inr ⟨rfl,rfl,rfl⟩,hM⟩))

theorem linear_prefix [Fintype O] (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (hl : (sideTree b x y p q).labels = (emptyNames O).val)
    {w B : ℝ} {j : ℕ} (hA : armEstimate D hρ.1 (ofTrial D hn hρ clock) b i x y p q w j B) :
    |linearResponse D hρ.1 (ofTrial D hn hρ clock) (withSide b x y (localPower D q w j))
        (pair (b 0) (b 1)) (sideTree b x y p q) i - prefixRun D clock hρ.1 p q w j| ≤
      4*mixedPrice D p q w j B := by
  let v := rowWeights D
  let Q := ofTrial D hn hρ clock
  let H := localPower D q w j
  have he := crossed_response Q D hρ.1 i b hν hb hx hy H hl
  have hu := interior_response D i b H hn hN hρ clock hb hxy hx hy p q v
  dsimp only at he hu
  rw [he,hu,add_assoc]
  change |prefixRun D clock hρ.1 p q w j + _ - prefixRun D clock hρ.1 p q w j| ≤ _
  rw [add_sub_cancel_left,show (4:ℝ) = 2 + 2 by norm_num,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (crossed_le Q D hρ.1 hA (.inl ⟨rfl,rfl⟩)) (crossed_le Q D hρ.1 hA (.inr ⟨rfl,rfl⟩)))

end
end SKSharp.Heat.Sites
