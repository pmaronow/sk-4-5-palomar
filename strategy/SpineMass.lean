module
public import SpineReady

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

namespace Deletion

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {keep : X → Prop} {g : CompactForest X → ℝ}

structure Normal (w : CompactWeights) : Prop where
  atomless : ∀ q, w.free {q} = 0
  agree : w.left = w.right
  terminal : ∀ a, 1 - w.free.real (Ioc a 1) = w.right a
  edge : ∀ {a b}, a ≤ b → w.right b - w.free.real (Ioo a b) = w.right a

lemma masses (ν : Measure ClockLevel) [IsFiniteMeasure ν] (ha : a ≤ p) :
    ν.real (Iic p) = ν.real (Iic a) + ν.real (Ioc a p) := by
  rw [← Iic_union_Ioc_eq_Iic ha]
  apply measureReal_union _ measurableSet_Ioc
  exact Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx hy.1

lemma normal (hm : s + ν.real univ = 1) (hν : ∀ q, ν {q} = 0) :
    Normal (.ofFree s ν) := by
  refine ⟨hν,CompactWeights.ofFree_agree _ _ hν,?_,?_⟩
  · intro a
    have he := masses ν (show a ≤ (1:ClockLevel) from a.property.2)
    rw [show Iic (1:ClockLevel) = univ from eq_univ_of_forall fun x => x.property.2] at he
    change 1 - ν.real (Ioc a 1) = s+ν.real (Iic a)
    linarith
  intro a b hab
  have h : ν.real (Ioo a b) = ν.real (Ioc a b) :=
    congrArg ENNReal.toReal (measure_congr (Ioo_ae_eq_Ioc' (hν b)))
  change s+ν.real (Iic b)-ν.real (Ioo a b) = s+ν.real (Iic a)
  rw [h,masses ν hab]
  ring

omit [IsFiniteMeasure ν] in
lemma edge_add {F : ClockLevel → ℝ} (hi : Integrable F ν) (hν : ∀ q, ν {q} = 0)
    (ha : a ≤ p) (hp : p ≤ q) :
    (∫ z in Ioc a q, F z ∂ν) =
    (∫ z in Ioo a p, F z ∂ν) + ∫ z in Ioc p q, F z ∂ν := by
  have he : Ioo a p =ᵐ[ν] Ioc a p := Ioo_ae_eq_Ioc' (hν p)
  rw [Measure.restrict_congr_set he,← Ioc_union_Ioc_eq_Ioc ha hp]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1)
    measurableSet_Ioc hi.integrableOn hi.integrableOn

end Deletion

end
end SKSharp.Heat
