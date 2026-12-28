module
public import SitesOrientation
public import SitesScalarAux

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

abbrev test (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n) (b : Fin 4 → O)
    (i : ℕ) (x y : O) (q : Level) (w : ℝ) (j : ℕ) :=
  guarded Q D ht (withSide b x y (localPower D q w j)) (pair (b 0) (b 1)) i

def auxCenter (Q : CompactRow n) (D : Trial) (b : Fin 4 → O) (i : ℕ) (r m d k : Name O)
    (ε : ℝ) (t q p : Level) (U₀ : Option Level) (w : ℝ) (j : ℕ) :=
  scalarFactor Q D.profile.val (pair (b 0) (b 1)) {i}
    ((sideFrame t (.cons (twig k) .nil)).plug (placed p b r m d U₀)) *
      (ε * detachedMean D t q p U₀ w j)

lemma scalar_pair_le (a b : O) (i : ℕ) :
    |scalarFactor Q μ (pair a b) {i} T| ≤ 16 := by
  apply (abs_scalarFactor Q μ _ (fun z => (pair_abs a b z).le) {i} T).trans
  norm_num [cumulantBound]

lemma compare_signed {A X ε C L : ℝ} (ha : |A| ≤ 16) (he : |ε| = 1) (hx : |X-C| ≤ L) :
    |A*(ε*X) - A*(ε*C)| ≤ 16*L := by
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,he,one_mul]
  exact mul_le_mul ha hx (abs_nonneg _) (by norm_num)

include h in
set_option maxHeartbeats 1300000 in
theorem aux_center (hN : 2 ≤ D.N) (w : ℝ) (j : ℕ) (htq : t ≤ q) (htp : t ≤ p)
    (hu : ∀ z ∈ U₀, p ≤ z) (hxy : x ≠ y)
    (hd : (k ::ₘ .inl x ::ₘ .inl y ::ₘ observed b r m d).Nodup)
    (ha : Auxiliary k (.inl x) (.inl y) t q R) :
    |test D ht Q b i x y q w j ((sideFrame t R).plug (placed p b r m d U₀)) -
      auxCenter Q D b i r m d k ε t q p U₀ w j| ≤ 16 * detachedPrice D t q p w j := by
  let c := fourNames b 2
  let l := fourNames b 1
  let A := activeBlock r m d c l U₀
  let T := placed p b r m d U₀
  let V := (sideFrame t R).plug T
  have hL : T.labels = observed b r m d := attached_labels ..
  have hn : V.labels.Nodup := by
    unfold V
    rw [frame_labels,ha.labels,hL,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,zero_add]
    exact hd
  have hnd := hn
  rw [show V = (sideFrame t R).plug T from rfl,frame_labels,hL,Multiset.nodup_add] at hnd
  have hA := hnd.2.1
  have hR := hnd.1
  have hT : T.forward t := ⟨htp,activeBlock_forward _ _ _ _ _ hu⟩
  have ho : V.forward 0 := frame_order R ha.order T hT
  have hs := h.separated V (frame_separate R t T hn
    (by rw [ha.labels]; simp) (by rw [hL]; simp [observed,activeLabels]))
  have hc := scalar_aux Q D.profile.val i T t (b 0) (b 1) ha.order ha.labels hT hn
    (by rw [hL]; exact h.observed_left)
    (by rw [hL]; simp [observed,activeLabels,fourNames])
    (by rw [hL]; exact h.marked)
  have hS : ∀ z ∈ ({k,.inl x,.inl y} : Finset (Name O)),
      (forestShapeLabels (forestShapeOf R).1).count z = 1 := by
    intro z hz
    exact forest_count R hR (by rw [ha.labels]; simpa using hz)
  let g := expectedSelfOverlap D (V.sharedLevel (mark i false) (mark i true))
  have hj := detached_bound D ht U₀ t hN w g j r m d c k (.inl x) (.inl y)
    A R htq hu (fun e => hxy (Sum.inl.inj e)) ho hn hS
    (activeBlock_trim hA U₀) (activeBlock_count hA U₀) ha.pair
  change |guarded Q D ht _ _ i V - _| ≤ _
  rw [guarded,ite_eq_left hn,ite_eq_right hs,h.physical D ht V w j,auxCenter,← hc]
  · exact compare_signed (scalar_pair_le Q D.profile.val V _ _ _) h.abs_sign hj
  · exact ho

end
end SKSharp.Heat.Sites
