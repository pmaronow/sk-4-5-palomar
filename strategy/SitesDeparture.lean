module
public import SitesAuxCenter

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

abbrev rowWeights (D : Trial) : CompactWeights := .ofFree D.s (freeMeasure D)

abbrev frameTest (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (b : Fin 4 → O) (i : ℕ) (x y : O) (q : Level) (w : ℝ) (j : ℕ)
    (T : CompactTree (Name O)) (S : Spine (Name O)) :=
  test D ht Q b i x y q w j (S.plug T)

lemma test_admissible [Fintype O] (w : ℝ) (j : ℕ) :
    Admissible (test D ht Q b i x y q w j) :=
  guarded_admissible Q D ht _ _ _ (fun z => (pair_abs _ _ z).le)

include h in
theorem departure_bound [Fintype O] (hN : 2 ≤ D.N) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (w : ℝ) (j : ℕ) (q : Level) (hu : ∀ z ∈ U₀, p ≤ z) :
    |departure (rowWeights D) k (min p q) (sideForest (.inl x) (.inl y) p q)
      (frameTest D ht Q b i x y q w j (placed p b r m d U₀))| ≤
        864*detachedPrice D (min p q) q p w j := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let l : Name O := .inl x
  let v : Name O := .inl y
  let K := sideForest l v p q
  let T := placed p b r m d U₀
  let B := frameTest D ht Q b i x y q w j T
  have hB : Single (min p q) K k B :=
    frame_fixed (test_admissible _ _ _ _ _) (guarded_stable _ _ _ _ _ _) _ _ _ T
  have hk : k ∉ ({l,v} : Finset (Name O)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨h.outer_ne x,h.outer_ne y⟩
  have hA {R : CompactForest (Name O)} (hr : Auxiliary k (.inl x) (.inl y) (min p q) q R) :=
    aux_center Q D ht U₀ (min p q) h hN w j (min_le_right p q) (min_le_left p q)
      hu hxy (h.nodup hb hxy hx hy) hr
  obtain ⟨ho,_,hsize⟩ := aux_initial l v p q
  have hC := detachedPrice_nonneg D (min p q) p q w j
  refine (departure_price D.s D.floorRange.1.le (freeMeasure D) (freeMass D) hν k _ K ho B hB
    hk (mul_nonneg (by norm_num) hC) (hA (aux_fresh p q hk))
    (fun R hr he hl => hA (aux_child p q hr he hl))).trans ?_
  have hs : (K.size:ℝ)^2 ≤ 9 := by
    have h₀ : (K.size:ℝ) ≤ 3 := by exact_mod_cast hsize
    nlinarith [Nat.cast_nonneg (α := ℝ) K.size]
  nlinarith [mul_le_mul_of_nonneg_right hs hC]

end
end SKSharp.Heat.Sites
