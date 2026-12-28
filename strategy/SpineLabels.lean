module
public import SpineRun
public import HeatRankLimit

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

theorem CompactWeights.ofFree_agree (s : ℝ) (ν : Measure ClockLevel)
    (h : ∀ p, ν {p} = 0) :
    (CompactWeights.ofFree s ν).left = (CompactWeights.ofFree s ν).right := by
  funext p
  simp only [CompactWeights.ofFree,Measure.real,measure_congr (Iio_ae_eq_Iic' (h p))]

theorem CompactTree.run_labels (w : CompactWeights) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (f g : CompactTree X → ℝ)
    (h : ∀ U, U.labels = (↑xs : Multiset X) + T.labels → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact h _ (zero_add _).symm
  | cons x xs ih =>
    apply choose_congr_on_labels
    intro u hu
    apply ih
    intro v hv
    apply h v
    rw [hv,hu]
    change _ = (x ::ₘ ↑xs) + T.labels
    rw [add_cons,cons_add]

theorem Rearranged.run_eq (e : Rearranged T U) (hw : w.left = w.right)
    (a : ClockLevel) (xs : List X)
    (hf : ∀ t u : CompactTree X, Rearranged t u → t.labels.Nodup → f t = f u)
    (hn : ((↑xs : Multiset X) + T.labels).Nodup) :
    T.run w a xs f = U.run w a xs f := by
  let g (t : CompactTree X) := if t.labels.Nodup then f t else 0
  have h : Stable g := by
    intro t u ht
    by_cases h₀ : t.labels.Nodup
    · simp only [g,← ht.labels,ite_eq_left h₀,hf t u ht h₀]
    · simp only [g,← ht.labels,ite_eq_right h₀]
  refine (run_labels w a xs T f g ?_).trans (((h.run hw xs a) e).trans (run_labels w a xs U g f ?_))
  · intro t ht
    exact (ite_eq_left (show t.labels.Nodup by rw [ht];exact hn)).symm
  intro t ht
  exact ite_eq_left (show t.labels.Nodup by rw [ht,← e.labels];exact hn)

end
end SKSharp.Heat
