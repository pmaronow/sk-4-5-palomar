module
public import KClockTiedChoice
public import SpineReady

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat.ClockPlateau
noncomputable section

variable (g : ClockLevel → ClockLevel)

def tail (a : ClockLevel) : Set ClockLevel := {r | a < r ∧ g r = g a}

def head (b : ClockLevel) : Set ClockLevel := {r | r < b ∧ g r = g b}

def lower (a b : ClockLevel) : Set ClockLevel := if g a < g b then tail g a else ∅

def upper (a b : ClockLevel) : Set ClockLevel := if g a < g b then head g b else Ioo a b

theorem measurable_tail (hg : Measurable g) (a : ClockLevel) : MeasurableSet (tail g a) :=
  measurableSet_Ioi.inter (measurableSet_eq_fun hg measurable_const)

theorem measurable_head (hg : Measurable g) (b : ClockLevel) : MeasurableSet (head g b) :=
  measurableSet_Iio.inter (measurableSet_eq_fun hg measurable_const)

theorem measurable_lower (hg : Measurable g) (a b : ClockLevel) : MeasurableSet (lower g a b) := by
  unfold lower
  split_ifs
  · exact measurable_tail g hg a
  · exact MeasurableSet.empty

theorem measurable_upper (hg : Measurable g) (a b : ClockLevel) : MeasurableSet (upper g a b) := by
  unfold upper
  split_ifs
  · exact measurable_head g hg b
  · exact measurableSet_Ioo

theorem source_Iio (hm : Monotone g) (b : ClockLevel) :
    Iio b = (g ⁻¹' Iio (g b)) ∪ head g b := by
  ext r
  change r < b ↔ g r < g b ∨ r < b ∧ g r = g b
  constructor
  · intro hr
    exact (lt_or_eq_of_le (hm hr.le)).imp_right (fun h => ⟨hr,h⟩)
  · rintro (h|h)
    · exact lt_of_not_ge (fun h' => h.not_ge (hm h'))
    · exact h.1

theorem image_Iic (hm : Monotone g) (a : ClockLevel) :
    g ⁻¹' Iic (g a) = Iic a ∪ tail g a := by
  ext r
  change g r ≤ g a ↔ r ≤ a ∨ a < r ∧ g r = g a
  constructor
  · intro hr
    by_cases h : r ≤ a
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_not_ge h,hr.antisymm (hm (le_of_not_ge h))⟩
  · rintro (h|⟨_,h⟩)
    · exact hm h
    · exact le_of_eq h

theorem terminal_partition (hm : Monotone g) (a : ClockLevel) :
    Ioc a (1:ClockLevel) = (g ⁻¹' Ioc (g a) 1) ∪ tail g a := by
  ext r
  change (a < r ∧ r ≤ 1) ↔ (g a < g r ∧ g r ≤ 1) ∨ (a < r ∧ g r = g a)
  constructor
  · intro hr
    rcases lt_or_eq_of_le (hm hr.1.le) with h|h
    · exact Or.inl ⟨h,(g r).property.2⟩
    · exact Or.inr ⟨hr.1,h.symm⟩
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact ⟨lt_of_not_ge (fun h' => h.not_ge (hm h')),r.property.2⟩
    · exact ⟨h,r.property.2⟩

theorem open_partition (hm : Monotone g) (a b : ClockLevel) (hab : a < b) :
    Ioo a b = ((g ⁻¹' Ioo (g a) (g b)) ∪ lower g a b) ∪ upper g a b := by
  by_cases h : g a < g b
  · ext r
    simp only [lower,upper,ite_eq_left h,mem_union,mem_preimage,mem_Ioo,tail,head,mem_ofPred_eq]
    constructor
    · intro hr
      rcases lt_or_eq_of_le (hm hr.1.le) with h₁|h₁
      · rcases lt_or_eq_of_le (hm hr.2.le) with h₂|h₂
        · exact Or.inl (Or.inl ⟨h₁,h₂⟩)
        · exact Or.inr ⟨hr.2,h₂⟩
      · exact Or.inl (Or.inr ⟨hr.1,h₁.symm⟩)
    · rintro ((⟨h₁,h₂⟩|⟨h₁,h₂⟩)|⟨h₁,h₂⟩)
      · exact ⟨lt_of_not_ge (fun hh => h₁.not_ge (hm hh)),lt_of_not_ge (fun hh => h₂.not_ge (hm hh))⟩
      · exact ⟨h₁,lt_of_not_ge (fun hh => h.not_ge (h₂ ▸ hm hh))⟩
      · exact ⟨lt_of_not_ge (fun hh => h.not_ge (h₂ ▸ hm hh)),h₁⟩
  · have he : g a = g b := (hm hab.le).antisymm (le_of_not_gt h)
    rw [lower,upper,ite_eq_right h,ite_eq_right h,←he,Ioo_self,preimage_empty,union_empty,empty_union]

theorem disjoint_open_lower (a b : ClockLevel) :
    Disjoint (g ⁻¹' Ioo (g a) (g b)) (lower g a b) := by
  by_cases h : g a < g b
  · rw [lower,ite_eq_left h]
    exact Set.disjoint_left.mpr fun r h₁ h₂ => h₁.1.ne h₂.2.symm
  · simp [lower,h]

theorem disjoint_open_upper (hm : Monotone g) (a b : ClockLevel) (hab : a < b) :
    Disjoint ((g ⁻¹' Ioo (g a) (g b)) ∪ lower g a b) (upper g a b) := by
  by_cases h : g a < g b
  · rw [lower,upper,ite_eq_left h,ite_eq_left h,Set.disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr fun r h₁ h₂ => h₁.2.ne h₂.2,
      Set.disjoint_left.mpr fun _ h₁ h₂ => h.ne (h₁.2.symm.trans h₂.2)⟩
  · have he : g a = g b := (hm hab.le).antisymm (le_of_not_gt h)
    rw [lower,upper,ite_eq_right h,ite_eq_right h,←he,Ioo_self,preimage_empty,union_empty]
    simp

theorem upper_fixed (hm : Monotone g) (a b : ClockLevel) {r : ClockLevel} (hr : r ∈ upper g a b) : g r = g b := by
  unfold upper at hr
  split_ifs at hr with h
  · exact hr.2
  · exact (hm hr.2.le).antisymm ((le_of_not_gt h).trans (hm hr.1.le))

theorem lower_fixed (a b : ClockLevel) {r : ClockLevel} (hr : r ∈ lower g a b) : g r = g a := by
  unfold lower at hr
  split_ifs at hr
  · exact hr.2
  · exact False.elim hr

section
variable (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ)

theorem right_mass (hm : Monotone g) (a : ClockLevel) :
    (CompactWeights.ofFree s (ν.map g)).right (g a) =
      (CompactWeights.ofFree s ν).right a + ν.real (tail g a) := by
  have hg := hm.measurable
  change s+(ν.map g).real (Iic (g a)) = (s+ν.real (Iic a))+ν.real (tail g a)
  have hDis : Disjoint (Iic a) (tail g a) :=
    Set.disjoint_left.mpr fun _ hl hr => not_lt_of_ge hl hr.1
  rw [map_measureReal_apply hg measurableSet_Iic,image_Iic g hm,
    measureReal_union hDis (measurable_tail g hg a),add_assoc]

theorem left_mass (hm : Monotone g) (a b : ClockLevel) (hab : a < b) :
    (CompactWeights.ofFree s ν).left b - ν.real (upper g a b) =
      (CompactWeights.ofFree s (ν.map g)).tiedLeft (g a) (g b) - ν.real (tail g a) + ν.real (lower g a b) := by
  have hg := hm.measurable
  by_cases h : g a < g b
  · have hDis : Disjoint (g ⁻¹' Iio (g b)) (head g b) :=
      Set.disjoint_left.mpr fun r hr h0 => (show g r < g b from hr).ne h0.2
    change s+ν.real (Iio b)-ν.real (upper g a b) =
      (if g a = g b then s+(ν.map g).real (Iic (g b)) else s+(ν.map g).real (Iio (g b)))-
        ν.real (tail g a)+ν.real (lower g a b)
    rw [upper,lower,ite_eq_left h,ite_eq_left h,ite_eq_right h.ne,
      map_measureReal_apply hg measurableSet_Iio,source_Iio g hm,
      measureReal_union hDis (measurable_head g hg b)]
    ring
  · have he : g a = g b := (hm hab.le).antisymm (le_of_not_gt h)
    have hset : Iio b = Iic a ∪ Ioo a b := by
      ext r
      change r < b ↔ r ≤ a ∨ (a < r ∧ r < b)
      exact ⟨fun hr => (le_or_gt r a).imp_right (fun h => ⟨h,hr⟩),
        fun h => h.elim (fun ha => ha.trans_lt hab) And.right⟩
    have hDis : Disjoint (Iic a) (Ioo a b) :=
      Set.disjoint_left.mpr fun _ hl hr => not_lt_of_ge hl hr.1
    rw [upper,lower,ite_eq_right h,ite_eq_right h,CompactWeights.tiedLeft,ite_eq_left he,
      ←he,right_mass g ν s hm a,measureReal_empty,add_zero]
    change s+ν.real (Iio b)-ν.real (Ioo a b) = s+ν.real (Iic a)+ν.real (tail g a)-ν.real (tail g a)
    rw [hset,measureReal_union hDis measurableSet_Ioo]
    ring

omit [IsFiniteMeasure ν] in

theorem integral_preimage (hg : Measurable g) (A : Set ClockLevel) (hA : MeasurableSet A)
    (F : ClockLevel → ℝ) (hF : Measurable F) :
    (∫ z in g ⁻¹' A,F (g z) ∂ν) = ∫ r in A,F r ∂ν.map g := by
  rw [Measure.restrict_map hg hA,integral_map hg.aemeasurable]
  exact hF.aestronglyMeasurable

omit [IsFiniteMeasure ν] in
theorem integral_terminal (hm : Monotone g) (a : ClockLevel)
    (F : ClockLevel → ℝ) (hF : Measurable F) (hI : Integrable (fun z => F (g z)) ν) :
    (∫ z in Ioc a 1,F (g z) ∂ν) =
      (∫ z in Ioc (g a) 1,F z ∂ν.map g)+ν.real (tail g a)*F (g a) := by
  have hg := hm.measurable
  have hDis : Disjoint (g ⁻¹' Ioc (g a) 1) (tail g a) :=
    Set.disjoint_left.mpr fun r hr h0 => hr.1.ne h0.2.symm
  rw [terminal_partition g hm,setIntegral_union hDis (measurable_tail g hg a)
    hI.integrableOn hI.integrableOn,integral_preimage g ν hg _ measurableSet_Ioc F hF]
  congr 1
  rw [setIntegral_congr_fun (measurable_tail g hg a) (fun r hr => congrArg F hr.2),
    integral_const,measureReal_restrict_apply_univ,smul_eq_mul]

omit [IsFiniteMeasure ν] in
theorem integral_open (hm : Monotone g) (a b : ClockLevel) (hab : a < b)
    (F : ClockLevel → ℝ) (hF : Measurable F) (hI : Integrable (fun z => F (g z)) ν) :
    (∫ z in Ioo a b,F (g z) ∂ν) =
      (∫ z in Ioo (g a) (g b),F z ∂ν.map g)+ν.real (lower g a b)*F (g a)+ν.real (upper g a b)*F (g b) := by
  have hg := hm.measurable
  rw [open_partition g hm a b hab,setIntegral_union (disjoint_open_upper g hm a b hab)
    (measurable_upper g hg a b) hI.integrableOn hI.integrableOn,
    setIntegral_union (disjoint_open_lower g a b)
      (measurable_lower g hg a b) hI.integrableOn hI.integrableOn,
    integral_preimage g ν hg _ measurableSet_Ioo F hF,
    setIntegral_congr_fun (measurable_lower g hg a b) (fun r hr => congrArg F (lower_fixed g a b hr)),
    setIntegral_congr_fun (measurable_upper g hg a b) (fun r hr => congrArg F (upper_fixed g hm a b hr))]
  simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]

end
end
end SKSharp.Heat.ClockPlateau
