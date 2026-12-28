module
public import SpineTensor
public import SpineLevel
public import HeatCompactCoefficients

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

open CompactShape QuantitativePaper QuantitativeFollowup
variable {n : ℕ}

namespace Rearranged

theorem endpoint_eq (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (b : ℝ) (φ : ClockLevel → ClockLevel)
    (F : CompactTree X → (X → Configuration n) → ℝ)
    (h : Rearranged T U) (hn : T.labels.Nodup) (hF : F T = F U) :
    endpointValue D μ b φ (fun s q z => F (realize s q) (readName s z)) T =
      endpointValue D μ b φ (fun s q z => F (realize s q) (readName s z)) U := by
  let t := (shapeOf T).1
  let v := (shapeOf T).2
  let u := (shapeOf U).1
  let z := (shapeOf U).2
  have ht : realize t v = T := realize_shapeOf T
  have hu : realize u z = U := realize_shapeOf U
  have hh : Rearranged (realize t v) (realize u z) := by rwa [ht,hu]
  have hc : (realize t v).labels.Nodup := ht.symm ▸ hn
  have hm := named_eq D μ b φ (F T) hh hc
  simp only [endpointValue,realize_shapeOf,← hF]
  exact hm

open MarkedNames SKRow.Schedule
open scoped BigOperators

variable {O : Type} {S V : CompactTree (Name O)}

lemma rest_eq (h : Rearranged S V) (hn : S.labels.Nodup)
    (α : ℝ) (g : ℝ → ℝ) (F : (O → Configuration n) → ℝ) (A : Cavity.Labels) :
    compactRestPart α g F A S = compactRestPart α g F A V := by
  funext z
  simp only [compactRestPart,compactRestPair,h.share,h.level _ _ hn]

theorem W_eq (h : Rearranged S V) (hn : S.labels.Nodup) (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (b : Bool) (A R : Cavity.Labels) :
    Q.W μ F L b A R S = Q.W μ F L b A R V := by
  refine endpoint_eq Q.physicalModel μ Q.floor id
    (fun t z => compactRestPart Q.alpha Q.center F A t (fun x => SKRow.restConfiguration (z x)) *
      lastPart L b R (fun x => z x (Fin.last n))) h hn ?_
  rw [h.rest_eq hn]

theorem m_eq (h : Rearranged S V) (hn : S.labels.Nodup) (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ) (b : Bool) (R : Cavity.Labels) :
    Q.m μ L b R S = Q.m μ L b R V :=
  endpoint_eq Q.scalarModel (μ.map Q.levelClock) Q.floor Q.levelClock
    (fun _ z => lastPart L b R (fun x => z x 0)) h hn rfl

end Rearranged

end
end SKSharp.Heat
