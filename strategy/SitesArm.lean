module
public import SitesMixedRow
public import EnergyStemResponse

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

def StemBudget (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) (B : ℝ) : Prop :=
  ∃ C : Level → ℝ, IntegrableOn C (Ioo 0 p) (freeMeasure D) ∧
    (∫ z in Ioo 0 p, C z ∂freeMeasure D) ≤ B ∧
    ∀ u : Option Level, (∀ z ∈ u, p ≤ z) → ∀ᵐ z ∂(freeMeasure D).restrict (Ioo 0 p),
      |stemMean D z (min p q) q p u w j| ≤ C z

theorem arm_estimate [Fintype O] (hN : 2 ≤ D.N) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    {w B : ℝ} {j : ℕ} (hStem : StemBudget D p q w j B) : armEstimate D ht Q b i x y p q w j B := by
  intro r m d k ε h
  obtain ⟨C,hC,hB,hZ⟩ := hStem
  refine arm_budget Q D ht h hN hν hb hxy hx hy w j p q C hC hB ?_ ?_
  · intro u hu
    let T := placed p b r m d u
    let A := activeBlock r m d (fourNames b 2) (fourNames b 1) u
    obtain ⟨ho,hn,ha⟩ := placed_support u hu (h.nodup hb hxy hx hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (hZ u hu).filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo_right (min_le_left p q)) le_rfl))] with z hz hc
    obtain ⟨ho',hn'⟩ := before_support (T:=T) hz.2 ho hn
    refine stem_weight Q D ht _ h w j ho' ?_
    intro g
    exact (congrArg abs (exterior_lb_eq_stem D hN ht p q z w g j r m d (fourNames b 2) k
      (.inl x) (.inl y) (fun e => hxy (Sum.inl.inj e)) A u hu ho' hn'
      (activeBlock_trim ha u) (activeBlock_count ha u))).trans_le hc

  · intro u hu
    let T := placed p b r m d u
    let A := activeBlock r m d (fourNames b 2) (fourNames b 1) u
    obtain ⟨ho,hn,ha⟩ := placed_support u hu (h.nodup hb hxy hx hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (hZ u hu).filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo_left (show (0:Level) ≤ min p q from bot_le)) le_rfl))] with z hz hc
    obtain ⟨ho',hn'⟩ := between_support (T:=T) hz ho hn
    refine stem_weight Q D ht _ h w j ho' ?_
    intro g
    exact (congrArg abs (exterior_onEdge_eq_stem D hN ht p q z w g j r m d (fourNames b 2) k
      (.inl x) (.inl y) (fun e => hxy (Sum.inl.inj e)) A u hu ho' hn'
      (activeBlock_trim ha u) (activeBlock_count ha u))).trans_le hc

end
end SKSharp.Heat.Sites
