module
public import SitesSwap
public import EnergySpineSideFrame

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

def sideForest (x y : X) (p q : Level) : CompactForest X :=
  if p < q then .cons (.fork q (two x y)) .nil else two x y

abbrev frame (x y : X) (p q : Level) : Spine X := sideFrame (min p q) (sideForest x y p q)

lemma frame_chart (z : Fin 4 → X) (x y : X) (p q : Level) :
    Rearranged ((frame x y p q).plug (star z p)) (chart z x y p q) := by
  refine Rearranged.trans ?_ (Rearranged.chart_spine z x y p q)
  unfold frame sideForest side
  rcases lt_or_ge q p with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,min_eq_right h.le]
    exact Rearranged.swap q .nil (two x y) (.cons (star z p) .nil) .nil
  · rw [ite_eq_right (not_lt.mpr h),min_eq_left h]
    split_ifs <;> exact .refl _

def interior (w : CompactWeights) (m k : X) (T : CompactTree X) (p : Level)
    (S : Spine X) (f : CompactTree X → ℝ) :=
  T.run w p [m,k] (fun U => f (S.plug U))

def innerFirst (w : CompactWeights) (m k : X) (T : CompactTree X) (p : Level)
    (S : Spine X) (f : CompactTree X → ℝ) :=
  T.choose w m p (fun U => S.exterior w k 0 p (fun R => f (R.plug U)))

def outerFirst (w : CompactWeights) (m k : X) (T : CompactTree X) (p : Level)
    (S : Spine X) (f : CompactTree X → ℝ) :=
  S.exterior w m 0 p (fun R => T.choose w k p (fun U => f (R.plug U)))

variable [Fintype O]

theorem split_response (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k)
    (H : PairSpin D → ℝ)
    (hl : (sideTree b x y p q).labels = (emptyNames O).val) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let F := guarded Q D ht (withSide b x y H) (pair (b 0) (b 1)) i
    let V := frame (Sum.inl (β := ℕ × Bool) x) (Sum.inl y) p q
    let A := starTree b p
    let u := mark (O := O) i false
    let v := mark (O := O) i true
    linearResponse D ht Q (withSide b x y H) (pair (b 0) (b 1)) (sideTree b x y p q) i =
      interior w u v A p V F + innerFirst w u v A p V F + outerFirst w u v A p V F := by
  intro w F V A u v
  have hf : Deletion.Ready F := guarded_ready Q D ht _ _ _ (fun z => (pair_abs _ _ z).le)
  have hw : w.left = w.right := CompactWeights.ofFree_agree _ _ hν
  have hr := hf.stable.run hw [u,v] 0 (frame_chart (fourNames b) (.inl x) (.inl y) p q)
  refine (guarded_run Q D ht _ _ i _ hl (chart_ordered ..)).trans (hr.symm.trans ?_)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  exact split_pair D.s hν u v 0 p V (four (fourNames b)) hf
    (guarded_star Q D ht _ _ i b (odd_side b hb hx hy H) hb)

end
end SKSharp.Heat.Sites
