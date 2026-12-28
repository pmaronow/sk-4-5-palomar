module
public import SpinePair
public import ShortThermalActiveSymmetry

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

theorem CompactForest.rename_append (e : X → X) (L R : CompactForest X) :
    (L.append R).rename e = (L.rename e).append (R.rename e) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp only [CompactForest.append,CompactForest.rename,ih]

theorem Spine.rename_plug (e : X → X) (S : Spine X) (T : CompactTree X)
    (h : ∀ z ∈ S.labels, e z = z) :
    (S.plug T).rename e = S.plug (T.rename e) := by
  induction S with
  | hole => rfl
  | fork q l S r ih =>
    simp only [Spine.labels,Multiset.mem_add] at h
    rw [plug,CompactTree.rename,CompactForest.rename_append,CompactForest.rename,
      CompactForest.rename_eq_self e l (fun x hx => h _ (.inl (.inl hx))),
      CompactForest.rename_eq_self e r (fun x hx => h _ (.inr hx)),
      ih (fun x hx => h _ (.inl (.inr hx)))]
    rfl

theorem Spine.swap_plug (S : Spine X) {T : CompactTree X} (h : (S.plug T).labels.Nodup)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) :
    (S.plug T).rename (Equiv.swap x y) = S.plug (T.rename (Equiv.swap x y)) := by
  rw [plug_labels,Multiset.nodup_add] at h
  apply S.rename_plug
  intro z hz
  have hn := Multiset.disjoint_left.mp h.2.2 hz
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hn (e.symm ▸ hx)) (fun e => hn (e.symm ▸ hy))

theorem Spine.star_mem (b : Fin 4 → X) (p : ClockLevel) (i : Fin 4) :
    b i ∈ (Spine.star b p).labels := by
  fin_cases i <;> simp [Spine.star,Spine.four,Thermal.indexedForest,CompactTree.labels,forestLabels,twig]

theorem Spine.star_exchange (b : Fin 4 → X) (hb : Function.Injective b) (p : ClockLevel) :
    Rearranged (Spine.star b p) ((Spine.star b p).rename (Equiv.swap (b 0) (b 3))) := by
  let e := Equiv.swap (b 0) (b 3)
  have h₁ : e (b 1) = b 1 := Equiv.swap_apply_of_ne_of_ne (hb.ne (by decide)) (hb.ne (by decide))
  have h₂ : e (b 2) = b 2 := Equiv.swap_apply_of_ne_of_ne (hb.ne (by decide)) (hb.ne (by decide))
  change Rearranged (.fork p (.cons (twig (b 0)) (.cons (twig (b 1)) (.cons (twig (b 2))
    (.cons (twig (b 3)) .nil))))) (.fork p (.cons (twig (e (b 0))) (.cons (twig (e (b 1)))
      (.cons (twig (e (b 2))) (.cons (twig (e (b 3))) .nil)))))
  rw [h₁,h₂,show e (b 0) = b 3 from Equiv.swap_apply_left ..,show e (b 3) = b 0 from Equiv.swap_apply_right ..]
  exact Rearranged.swapArms p .nil (.cons (twig (b 1)) (.cons (twig (b 2)) .nil))
    .nil (twig (b 0)) (twig (b 3))

theorem Spine.exchange (S : Spine X) (b : Fin 4 → X) (hb : Function.Injective b) (p : ClockLevel)
    (h : (S.plug (Spine.star b p)).labels.Nodup) :
    Rearranged (S.plug (Spine.star b p))
      ((S.plug (Spine.star b p)).rename (Equiv.swap (b 0) (b 3))) := by
  rw [S.swap_plug h (Spine.star_mem b p 0) (Spine.star_mem b p 3)]
  exact (Spine.star_exchange b hb p).spine S

end
end SKSharp.Heat
