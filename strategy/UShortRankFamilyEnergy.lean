module
public import UShortLinkedOrientation

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def rankHistoryMark {T : Type*} (ζ : Measure Level) (x : T → ℝ)
    (q : T → Level) : Option ℝ → T → Level
  | none => q
  | some u => rankMark ζ u ∘ x

def rankHistoryActive {T : Type*} [MeasurableSpace T] (ζ : Measure Level) (x : T → ℝ) (χ : Measure T) : Option ℝ → Prop
  | none => True
  | some u => ∀ᵐ z ∂χ, x z+u ∈ Ioo 0 (ζ.real univ)

theorem rankHistoryMark_rebase (ζ : Measure Level) (x u v : ℝ) :
    rankMark ζ (v-u) (x+u) = rankMark ζ v x := by
  unfold rankMark
  congr 1
  ring

theorem rankHistory_marginal {T : Type*} [MeasurableSpace T]
    {ζ : Measure Level} [IsFiniteMeasure ζ] {χ : Measure T} {x : T → ℝ} {q : T → Level}
    (hx : Measurable x) (hχ : χ.map x ≤ volume) (hqζ : χ.map q ≤ ζ) {u : Option ℝ}
    (hu : rankHistoryActive ζ x χ u) :
    χ.map (rankHistoryMark ζ x q u) ≤ ζ := by
  cases u with
  | none => exact hqζ
  | some u => exact rankMark_list_marginal hx hχ hu

set_option maxHeartbeats 1400000 in
theorem rank_family_high_of_linked {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {ζ : Measure Level} [IsFiniteMeasure ζ]
    {x : T → ℝ} {q : T → Level} (hx : Measurable x) (hq : Measurable q)
    (hχ : χ.map x ≤ volume) (hqζ : χ.map q ≤ ζ)
    (h₀ : ∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ))
    {W L : ℝ} (J : ℕ)
    (hLinked : ∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z)))
    (hLink : ∀ {y : T → ℝ} {p : T → Level} {w : ℝ},
      Measurable y → Measurable p → χ.map y ≤ volume → χ.map p ≤ ζ →
      (∀ᵐ z ∂χ, y z ∈ Ioo 0 (ζ.real univ)) →
      (∀ᵐ z ∂χ, y z+w ∈ Ioo 0 (ζ.real univ)) →
      (∀ᵐ z ∂χ, cellIndex W (p z) = cellIndex W (rankMark ζ 0 (y z))) →
      ∀ d e : Bool, weightedMixedMoment D χ (if d then rankMark ζ w ∘ y else p)
        (if e then rankMark ζ w ∘ y else p) W (2*J) ≤ L)
    {u v : Option ℝ} (hu : rankHistoryActive ζ x χ u) (hv : rankHistoryActive ζ x χ v) :
    weightedMixedMoment D χ (rankHistoryMark ζ x q u) (rankHistoryMark ζ x q v) W (2*J) ≤ L := by
  cases u with
  | none =>
    cases v with
    | none =>
      exact hLink (w:=0) hx hq hχ hqζ h₀ (by simpa only [add_zero] using h₀) hLinked false false
    | some v =>
      exact hLink hx hq hχ hqζ h₀ hv hLinked false true
  | some u =>
    cases v with
    | none =>
      exact hLink hx hq hχ hqζ h₀ hu hLinked true false
    | some v =>
      let y (z : T) := x z+u
      have hy : Measurable y := hx.add_const _
      have hyVol : χ.map y ≤ volume := by
        have hAdd : Measurable (fun r : ℝ => r+u) := measurable_id.add_const _
        change χ.map ((fun r : ℝ => r+u) ∘ x) ≤ volume
        rw [← Measure.map_map hAdd hx]
        exact (Measure.map_mono hχ hAdd).trans_eq (map_add_right_eq_self volume u)
      let p := rankMark ζ u ∘ x
      have hp : Measurable p := (rankMark_measurable ζ u).comp hx
      have hpζ := rankMark_list_marginal hx hχ hu
      have hA : ∀ᵐ z ∂χ, y z ∈ Ioo 0 (ζ.real univ) := hu
      have hB : ∀ᵐ z ∂χ, y z+(v-u) ∈ Ioo 0 (ζ.real univ) := by
        change ∀ᵐ z ∂χ, x z+v ∈ Ioo 0 (ζ.real univ) at hv
        filter_upwards [hv] with z hz
        simpa only [y,show x z+u+(v-u)=x z+v by ring] using hz
      have hEq : ∀ᵐ z ∂χ, cellIndex W (p z) = cellIndex W (rankMark ζ 0 (y z)) :=
        .of_forall fun z => by simp only [p,Function.comp_apply,rankMark,y,add_zero]
      have h := hLink hy hp hyVol hpζ hA hB hEq false true
      have hRead : rankMark ζ (v-u) ∘ y = rankMark ζ v ∘ x :=
        funext fun z => rankHistoryMark_rebase ζ (x z) u v
      change weightedMixedMoment D χ p (rankMark ζ (v-u) ∘ y) W (2*J) ≤ L at h
      rw [hRead] at h
      exact h

end
end SKSharp.UpperFlank
