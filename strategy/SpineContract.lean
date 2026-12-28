module
public import SpineMass
public import SpineOrder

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

def contract (p : ClockLevel) : CompactForest X → Option (CompactTree X)
  | .nil => none
  | .cons t .nil => some t
  | .cons t (.cons u us) => some (.fork p (.cons t (.cons u us)))

lemma trim_fork (keep : X → Prop) (p : ClockLevel) (L : CompactForest X) :
    (fork p L).trimKeep keep = contract p (L.trimKeep keep) := by
  rw [trimKeep]
  cases L.trimKeep keep with
  | nil => rfl
  | cons t ts => cases ts <;> rfl

lemma has_branch (h : L ≠ .nil) (p : ClockLevel) : ∃ t, contract p L = some t := by
  cases L with
  | nil => exact False.elim (h rfl)
  | cons t ts => cases ts <;> exact ⟨_,rfl⟩

mutual
  theorem trimOrder (keep : X → Prop) (a : ClockLevel) (t : CompactTree X) (h : Ordered a t) :
      ∀ u, t.trimKeep keep = some u → Ordered a u := by
    cases t with
    | leaf A =>
      intro u hu
      simp only [trimKeep] at hu
      split at hu
      · contradiction
      · cases hu; trivial
    | fork p l =>
      intro u hu
      rw [trim_fork] at hu
      have he := trimForestOrder keep p l h.2
      cases e : l.trimKeep keep with
      | nil => rw [e,contract] at hu; contradiction
      | cons t ts =>
        cases ts with
        | nil =>
          rw [e,contract] at hu
          cases hu
          rw [e] at he
          exact Ordered.mono he.1 h.1
        | cons t' ts =>
          rw [e,contract] at hu
          cases hu
          exact ⟨h.1,e ▸ he⟩
  termination_by structural t

  theorem trimForestOrder (keep : X → Prop) (a : ClockLevel) (l : CompactForest X)
      (h : OrderedForest a l) : OrderedForest a (l.trimKeep keep) := by
    cases l with
    | nil => trivial
    | cons t ts =>
      rw [CompactForest.trimKeep]
      have he := trimForestOrder keep a ts h.2
      cases e : t.trimKeep keep with
      | none => exact he
      | some u => exact ⟨trimOrder keep a t h.1 u e,he⟩
  termination_by structural l
end

lemma choose_lower [IsFiniteMeasure w.free] (hw : Normal w) (x : X)
    (ha : a ≤ p) (ht : Ordered p T) (hf : Ready f) :
    T.choose w x a f =
      T.choose w x p f - ∫ z in Ioo a p, f (branchAt z x T) ∂w.free := by
  have hi := hf.edge x T w.free
  cases T with
  | leaf A =>
    rw [choose,choose,edge_add hi hw.atomless ha (show p ≤ 1 from p.property.2)]
    ring
  | fork q cs =>
    have he := edge_add hi hw.atomless ha ht.1
    rw [choose,choose,Measure.restrict_congr_set
        (show Ioo a q =ᵐ[w.free] Ioc a q from Ioo_ae_eq_Ioc' (hw.atomless q)),
      Measure.restrict_congr_set
        (show Ioo p q =ᵐ[w.free] Ioc p q from Ioo_ae_eq_Ioc' (hw.atomless q)),he]
    ring

end Deletion

end
end SKSharp.Heat
