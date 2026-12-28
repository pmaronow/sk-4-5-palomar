module
public import SpineExchange
public import ShortThermalTreeNames

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine

def unhit (p : ClockLevel) (a d : X) (L M : CompactForest X) : CompactTree X :=
  .fork p (L.append (.cons (twig a) (M.append (.cons (twig d) .nil))))

lemma unhit_labels (p : ClockLevel) (a d : X) (L M : CompactForest X) :
    (unhit p a d L M).labels = (a ::ₘ d ::ₘ (forestLabels L + forestLabels M)) := by
  simp [unhit,CompactTree.labels,append_labels,forestLabels,twig]
  rw [← add_assoc,add_comm,Multiset.singleton_add]

lemma unhit_exchange (p : ClockLevel) (a d : X) (L M : CompactForest X) (S : Spine X)
    (hn : (S.plug (unhit p a d L M)).labels.Nodup) :
    Rearranged (S.plug (unhit p a d L M))
      ((S.plug (unhit p a d L M)).rename (Equiv.swap a d)) := by
  rw [S.swap_plug hn (by simp [unhit_labels]) (by simp [unhit_labels])]
  rw [plug_labels,Multiset.nodup_add] at hn
  have h := hn.2.1
  simp only [unhit_labels,Multiset.nodup_cons,Multiset.mem_cons,Multiset.mem_add,not_or] at h
  have hl : L.rename (Equiv.swap a d) = L :=
    CompactForest.rename_eq_self _ _ (fun b hb => Equiv.swap_apply_of_ne_of_ne
      (fun e => h.1.2.1 (e ▸ hb)) (fun e => h.2.1.1 (e ▸ hb)))
  have hm : M.rename (Equiv.swap a d) = M :=
    CompactForest.rename_eq_self _ _ (fun b hb => Equiv.swap_apply_of_ne_of_ne
      (fun e => h.1.2.2 (e ▸ hb)) (fun e => h.2.1.2 (e ▸ hb)))
  simp only [unhit,CompactTree.rename,CompactForest.rename_append,CompactForest.rename,
    CompactTree.rename_twig,hl,hm,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact (Rearranged.swapArms p L M .nil (twig a) (twig d)).spine S

end Spine

end
end SKSharp.Heat
