module
public import SitesDeparture
public import SpineStems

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

lemma placed_support (hu : ∀ z ∈ U₀, p ≤ z)
    (hd : (k ::ₘ .inl x ::ₘ .inl y ::ₘ observed b r m d).Nodup) :
    let T := placed p b r m d U₀
    T.forward p ∧ (k ::ₘ .inl x ::ₘ .inl y ::ₘ T.labels).Nodup ∧
      (observed b r m d).Nodup := by
  let T := placed p b r m d U₀
  have hl : T.labels = observed b r m d := attached_labels ..
  have hs := hd
  simp only [Multiset.nodup_cons] at hs
  refine ⟨⟨le_rfl,activeBlock_forward _ _ _ _ _ hu⟩,?_,?_⟩
  · change (k ::ₘ .inl x ::ₘ .inl y ::ₘ T.labels).Nodup
    rwa [hl]
  · exact hs.2.2.2

include h in
lemma stem_weight (w : ℝ) (j : ℕ) (ho : T.forward 0) {C : ℝ}
    (he : ∀ g, |T.namedEval (trialCompleted D ht) D.profile.val D.s
      (exteriorPayoff D q w g j r m d (fourNames b 2) k (.inl x) (.inl y))| ≤ C) :
    |test D ht Q b i x y q w j T| ≤ 16*C := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (he 0)
  have hh : 0 ≤ 16*C := mul_nonneg (by norm_num) hc
  unfold test guarded
  split_ifs
  · simpa
  · rw [abs_mul,h.physical D ht T w j ho,abs_mul,h.abs_sign,one_mul]
    exact mul_le_mul (scalar_pair_le Q D.profile.val T _ _ _) (he _) (abs_nonneg _) (by norm_num)
  · simpa

end
end SKSharp.Heat.Sites
