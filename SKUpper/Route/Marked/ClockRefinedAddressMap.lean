module
public import SKUpper.Route.Marked.ClockSupportingRefinement
public import SKUpper.Route.Marked.ClockContactDegree
import all SKUpper.MarkedAdapters.FiniteClockEntryMesh
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route.MarkedHeat
open private integralIoc_of_openMassZero from SKUpper.MarkedAdapters.FiniteClockEntryMesh

theorem clockFineIntervals_integral {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q)
    (hMass : ∀ p, (R.μ : Measure Level) (Ioo (q (p+1)) (q p)) = 0)
    (n l : ℕ) (F : Level → ℝ)
    (hf : Integrable F (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    (∫ r in Ioc (q (n+l)) (q n), F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∑ p ∈ Finset.range l, (Paper.parisiCDF R.μ (q (n+p)) -
        Paper.parisiCDF R.μ (q (n+p+1))) * F (q (n+p)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hab : q (n+l+1) ≤ q (n+l) := hq (Nat.le_succ _)
    have hbc : q (n+l) ≤ q n := hq (Nat.le_add_right n l)
    have hset : Ioc (q (n+(l+1))) (q n) = Ioc (q (n+l)) (q n) ∪ Ioc (q (n+l+1)) (q (n+l)) :=
      (Ioc_union_Ioc_eq_Ioc hab hbc).symm.trans (union_comm _ _)
    have hdis : Disjoint (Ioc (q (n+l)) (q n)) (Ioc (q (n+l+1)) (q (n+l))) :=
      Set.disjoint_left.mpr fun _ h g => h.1.not_ge g.2
    rw [hset,setIntegral_union hdis measurableSet_Ioc hf.integrableOn hf.integrableOn,ih,Finset.sum_range_succ]
    rw [integralIoc_of_openMassZero R hr _ _ hab (hMass (n+l)) F]

@[reducible] def forkVertexReadout {d : ℕ} {A : Type} {T U : FiniteTerminalGenealogy d}
    (r : A) (f : FiniteCascadeRecordVertex T → A) (g : FiniteCascadeRecordVertex U → A) :
    FiniteCascadeRecordVertex (.fork T U) → A
  | .root _ => r
  | .left v => f v
  | .right v => g v

@[reducible] def advanceVertexReadout {d : ℕ} {A : Type} {T : FiniteTerminalGenealogy d}
    (r : A) (f : FiniteCascadeRecordVertex T → A) : FiniteCascadeRecordVertex (.advance T) → A
  | .root _ => r
  | .child v => f v

@[reducible] def paddedVertexAddress {v d : ℕ} (T : FiniteTerminalGenealogy d)
    (branch : Fin (v+1)) (q : ℕ → Level) (old : FiniteCascadeRecordVertex T → TreeAddress v) :
    (n : ℕ) → FiniteCascadeRecordVertex (observationTreePad T n) → TreeAddress v
  | 0 => old
  | n+1 => advanceVertexReadout (branch,q (d+n+1)) (paddedVertexAddress T branch q old n)

namespace ClockRefinementGrid

variable {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j)

@[reducible] def vertexAddress (C₀ : ClockRefinementGrid M j) {k : ℕ} (H : HistoryTree k) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → List FieldStep →
      FiniteCascadeRecordVertex (observationRefineTree C₀.padding T) → TreeAddress H.vertices
  | _, .leaf => fun p _ => H.contraction.point p
  | _, @FiniteTerminalGenealogy.advance d T => fun p =>
    let u := p++[.advance]
    advanceVertexReadout (H.contraction.point p)
      (paddedVertexAddress (observationRefineTree C₀.padding T) (H.contraction.point u).1
        (C₀.refinedLevel H.original.level) (vertexAddress C₀ H T u) (C₀.padding d))
  | _, .fork T U => fun p =>
    forkVertexReadout (H.contraction.point p)
      (vertexAddress C₀ H T (p++[.left])) (vertexAddress C₀ H U (p++[.right]))

theorem vertexAddress_root {k d : ℕ} (H : HistoryTree k) (T : FiniteTerminalGenealogy d)
    (p : List FieldStep) : C.vertexAddress H T p (.root (observationRefineTree C.padding T)) =
      H.contraction.point p := by cases T <;> rfl

end ClockRefinementGrid
end SKUpper.Route.MarkedHeat
