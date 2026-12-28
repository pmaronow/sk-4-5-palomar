module
public import SpineBothOrders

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

lemma guarded_unhit (hG : OddEnds G b) (S : Spine (Name O)) (A B : CompactForest (Name O)) :
    guarded Q D ht G L i (S.plug (unhit p (fourNames b 0) (fourNames b 3) A B)) = 0 :=
  guarded_swap Q D ht G L i _ b hG (unhit_exchange _ _ _ _ _ S)

variable [Fintype O]

theorem crossed_response (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k)
    (H : PairSpin D → ℝ)
    (hl : (sideTree b x y p q).labels = (emptyNames O).val) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let F := guarded Q D ht (withSide b x y H) (pair (b 0) (b 1)) i
    let V := frame (Sum.inl (β := ℕ × Bool) x) (Sum.inl y) p q
    let u := mark (O := O) i false
    let v := mark (O := O) i true
    linearResponse D ht Q (withSide b x y H) (pair (b 0) (b 1)) (sideTree b x y p q) i =
      interior w u v (starTree b p) p V F +
        crossed w u v (fourNames b) p V F + crossed w v u (fourNames b) p V F := by
  intro w F V u v
  have hf : Admissible F := guarded_admissible Q D ht _ _ i (fun z => (pair_abs _ _ z).le)
  have hs : Rearranged.Stable F := guarded_stable Q D ht _ _ i
  have hz := guarded_unhit (p := p) Q D ht _ (pair (b 0) (b 1)) i b (odd_side b hb hx hy H)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  exact (split_response Q D ht i b hν hb hx hy H hl).trans
    (congrArg₂ (· + ·) (congrArg (_ + ·) (inner_first w u v _ p V hs hz))
      (outer_first D.s (freeMeasure D) v u _ p (min p q) _ hf hs hz))

end
end SKSharp.Heat.Sites
