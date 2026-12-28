module
public import KCompactRetiming
public import HeatPruneCompact
public import HeatGridEmbed

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.retime_trim (g : ClockLevel → ClockLevel) (keep : X → Prop) (T : CompactTree X) :
      (T.retimeClocks g).trimKeep keep = (T.trimKeep keep).map (CompactTree.retimeClocks g) := by
    cases T with
    | leaf A =>
      simp only [CompactTree.retimeClocks,CompactTree.trimKeep]
      split <;> rfl
    | fork q cs =>
      have h := CompactForest.retime_trim g keep cs
      simp only [CompactTree.retimeClocks,CompactTree.trimKeep,h]
      cases cs.trimKeep keep with
      | nil => rfl
      | cons t ts => cases ts <;> rfl
  termination_by structural T

  theorem CompactForest.retime_trim (g : ClockLevel → ClockLevel) (keep : X → Prop) (cs : CompactForest X) :
      (cs.retimeClocks g).trimKeep keep = (cs.trimKeep keep).retimeClocks g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht := CompactTree.retime_trim g keep t
      have hs := CompactForest.retime_trim g keep ts
      simp only [CompactForest.retimeClocks,CompactForest.trimKeep,ht,hs]
      cases t.trimKeep keep <;> rfl
  termination_by structural cs
end

mutual
  @[simp] theorem CompactTree.retime_labels (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact CompactForest.retime_labels g cs
  termination_by structural T

  @[simp] theorem CompactForest.retime_labels (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks,CompactTree.forestLabels,CompactTree.retime_labels g t,CompactForest.retime_labels g ts]
  termination_by structural cs
end

mutual
  theorem CompactTree.retime_eq_of_fixed (g : ClockLevel → ClockLevel) (T : CompactTree X)
      (h : ∀ q ∈ T.forkNodes, g q = q) : T.retimeClocks g = T := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.forkNodes] at h
      simp only [CompactTree.retimeClocks,h q (Finset.mem_insert_self _ _),
        CompactForest.retime_eq_of_fixed g cs (fun r hr => h r (Finset.mem_insert_of_mem hr))]
  termination_by structural T

  theorem CompactForest.retime_eq_of_fixed (g : ClockLevel → ClockLevel) (cs : CompactForest X)
      (h : ∀ q ∈ CompactTree.forestForkNodes cs, g q = q) : cs.retimeClocks g = cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactTree.forestForkNodes,Finset.mem_union] at h
      simp only [CompactForest.retimeClocks,CompactTree.retime_eq_of_fixed g t (fun r hr => h r (Or.inl hr)),
        CompactForest.retime_eq_of_fixed g ts (fun r hr => h r (Or.inr hr))]
  termination_by structural cs
end

theorem CompactTree.trim_retime_update_of_absent (p q : ClockLevel) (keep : X → Prop)
    (T U : CompactTree X) (ht : T.trimKeep keep = some U) (hp : p ∉ U.forkNodes) :
    (T.retimeClocks (Function.update id p q)).trimKeep keep = some U := by
  rw [retime_trim,ht,Option.map_some,retime_eq_of_fixed]
  intro r hr
  have he : r ≠ p := fun h => hp (h ▸ hr)
  rw [Function.update_of_ne he,id_eq]

theorem RetimesSignedWeights.ofFree_update (s : ℝ) (ν : Measure ClockLevel) (p q : ClockLevel)
    (hν : ν (uIcc p q) = 0) :
    RetimesSignedWeights (CompactWeights.ofFree s ν) (Function.update id p q) := by
  have hfree : (CompactWeights.ofFree s ν).free (uIcc p q) = 0 := hν
  have hae : ∀ᵐ r ∂ν, r ∉ uIcc p q := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hν
  have hcmp (r : ClockLevel) (hr : r ∉ uIcc p q) : (r < p ∧ r < q) ∨ (p < r ∧ q < r) := by
    rw [uIcc,mem_Icc,not_and_or,not_le,not_le,lt_min_iff,max_lt_iff] at hr
    exact hr
  have hL : Iio p =ᵐ[ν] Iio q := by
    filter_upwards [hae] with r hr
    apply propext
    rcases hcmp r hr with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact ⟨fun _ => hq,fun _ => hp⟩
    · exact ⟨fun h => False.elim ((not_lt_of_ge hp.le) h),fun h => False.elim ((not_lt_of_ge hq.le) h)⟩
  have hR : Iic p =ᵐ[ν] Iic q := by
    filter_upwards [hae] with r hr
    apply propext
    rcases hcmp r hr with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact ⟨fun _ => hq.le,fun _ => hp.le⟩
    · exact ⟨fun h => False.elim ((not_le_of_gt hp) h),fun h => False.elim ((not_le_of_gt hq) h)⟩
  exact RetimesSignedWeights.update _ p q hfree
    (by simp only [CompactWeights.ofFree,Measure.real,measure_congr hL])
    (by simp only [CompactWeights.ofFree,Measure.real,measure_congr hR])

end
end SKSharp.Heat
