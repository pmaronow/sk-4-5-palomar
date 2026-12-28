module
public import SitesDetached
public import SpineAuxCases
public import ShortThermalOppositeArm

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

structure Oriented (b : Fin 4 → O) (i : ℕ) (r m d k : Name O) (ε : ℝ) : Prop where
  ends : (r = fourNames b 0 ∧ d = fourNames b 3 ∧ ε = 1) ∨
    (r = fourNames b 3 ∧ d = fourNames b 0 ∧ ε = -1)
  marks : (m = mark i false ∧ k = mark i true) ∨ (m = mark i true ∧ k = mark i false)

abbrev observed (b : Fin 4 → O) (r m d : Name O) :=
  activeLabels r m d (fourNames b 2) (fourNames b 1)

abbrev placed (p : Level) (b : Fin 4 → O) (r m d : Name O) (u : Option Level) :=
  attached p r m d (fourNames b 2) (fourNames b 1) u

namespace Oriented

variable {b : Fin 4 → O} {i : ℕ} {ε : ℝ} (h : Oriented b i r m d k ε)
include h

lemma abs_sign : |ε| = 1 := by
  rcases h.ends with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num

lemma observed_left : .inl (b 0) ∈ observed b r m d := by
  rcases h.ends with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [observed,activeLabels,fourNames]

lemma marked (j : Bool) : mark i j = k ∨ mark i j ∈ observed b r m d := by
  rcases h.marks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases j <;> simp [observed,activeLabels]

lemma outer_ne (x : O) : k ≠ .inl x := by
  rcases h.marks with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [mark]

lemma nodup (hb : Function.Injective b) (hxy : x ≠ y)
    (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j) :
    (k ::ₘ .inl x ::ₘ .inl y ::ₘ observed b r m d).Nodup := by
  obtain ⟨he,hm⟩ := h
  rcases he with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Multiset.nodup_cons,observed,activeLabels,fourNames,mark,hxy,hx,hy,hb.eq_iff]

lemma separated (hsep : ¬T.shareLeaf m k) : ¬T.shareLeaf (mark i false) (mark i true) := by
  rcases h.marks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hsep
  · exact fun he => hsep ((CompactTree.shareLeaf_symm T _ _).mp he)

lemma spin_value (z : Name O → Configuration D.N) :
    atPair i z = overlap D.N (z m) (z k) := by
  rcases h.marks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact symm_overlap _ _

lemma oriented_value (w g : ℝ) (j : ℕ) (z : Name O → Configuration D.N) :
    (atPair i z - g)*withSide b x y (localPower D q w j) (old z) =
      ε * exteriorPayoff D q w g j r m d (fourNames b 2) k (.inl x) (.inl y) z := by
  rw [h.spin_value D]
  rcases h.ends with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [withSide,exteriorPayoff,selectedExteriorOverlap,delta,fourNames,Function.comp_apply,old] <;> ring

lemma physical (w : ℝ) (j : ℕ) (ho : T.forward 0) :
    let g := expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))
    clipped D ht (withSide b x y (localPower D q w j)) i T =
      ε * T.namedEval (trialCompleted D ht) D.profile.val D.s
        (exteriorPayoff D q w g j r m d (fourNames b 2) k (.inl x) (.inl y)) := by
  intro g
  rw [clipped_forward _ _ _ _ _ ho,response,← CompactTree.namedEval_const_mul]
  exact congrArg (CompactTree.namedEval _ _ _ _) (funext (h.oriented_value D w g j))

end Oriented

end
end SKSharp.Heat.Sites
