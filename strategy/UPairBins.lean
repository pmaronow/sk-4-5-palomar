module
public import SidesBins

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def cellIndex (W x : ℝ) : ℕ := ⌊x/W⌋₊

theorem cellIndex_mono {W : ℝ} (hW : 0 ≤ W) : Monotone (cellIndex W) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right h hW)

theorem cellIndex_measurable (W : ℝ) : Measurable (cellIndex W) :=
  Nat.measurable_floor.comp (measurable_id.div_const _)

theorem mem_cellIndex_bin {W x : ℝ} (hW : 0 < W) (hx : 0 ≤ x) :
    x ∈ Sides.bin W (cellIndex W x) := by
  exact ⟨(le_div_iff₀ hW).mp (Nat.floor_le (div_nonneg hx hW.le)),
    (div_lt_iff₀ hW).mp (Nat.lt_floor_add_one _)⟩

theorem cellIndex_of_mem_bin {W x : ℝ} (hW : 0 < W) {i : ℕ}
    (hx : x ∈ Sides.bin W i) : cellIndex W x = i := by
  have hx₀ : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg i) hW.le).trans hx.1
  have h₀ : (i:ℝ) ≤ x/W := (le_div_iff₀ hW).mpr hx.1
  have h₁ : x/W < (i:ℝ)+1 := (div_lt_iff₀ hW).mpr hx.2
  exact (Nat.floor_eq_iff (div_nonneg hx₀ hW.le)).mpr ⟨h₀,h₁⟩

theorem pair_keys_eq {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (h : a+b = a'+b') : a = a' ∧ b = b' := by omega

set_option maxHeartbeats 900000 in
theorem monotone_pair_cover {T : Type*} [MeasurableSpace T] {S : Set T}
    {f g : T → Level} {x : T → ℝ} {W H : ℝ}
    (hW : 0 < W) (hH : 0 ≤ H) (hS : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g)
    (hRange : ∀ z ∈ S, (f z:ℝ) ≤ H ∧ (g z:ℝ) ≤ H)
    (hMono : ∀ y ∈ S, ∀ z ∈ S, x y ≤ x z → f y ≤ f z ∧ g y ≤ g z) :
    ∃ M : ℕ, (M:ℝ) ≤ 1+2*H/W ∧ ∃ E : Fin M → Set T,
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ S) ∧
      (∀ z ∈ S, ∃ i, z ∈ E i) ∧
      (∀ i, ∀ y ∈ E i, ∀ z ∈ E i,
        cellIndex W (f y) = cellIndex W (f z) ∧ cellIndex W (g y) = cellIndex W (g z)) := by
  let N := cellIndex W H
  let M := 2*N+1
  let α := fun z => cellIndex W (f z)
  let β := fun z => cellIndex W (g z)
  let E := fun i : Fin M => S ∩ (fun z => α z+β z) ⁻¹' {i.val}
  have hN : (N:ℝ) ≤ H/W := Nat.floor_le (div_nonneg hH hW.le)
  have hM : (M:ℝ) ≤ 1+2*H/W := by
    dsimp [M]
    push_cast
    rw [mul_div_assoc]
    linarith only [hN]
  have hmeas : Measurable (fun z => α z+β z) := ((cellIndex_measurable W).comp
    (measurable_subtype_coe.comp hf)).add ((cellIndex_measurable W).comp (measurable_subtype_coe.comp hg))
  refine ⟨M,hM,E,fun i => hS.inter (hmeas (measurableSet_singleton (i.val))),fun i => inter_subset_left,?_,?_⟩
  · intro z hz
    have ha := cellIndex_mono hW.le (hRange z hz).1
    have hb := cellIndex_mono hW.le (hRange z hz).2
    have hlt : α z+β z < M := by dsimp [M,α,β,N] at ⊢; omega
    exact ⟨⟨α z+β z,hlt⟩,hz,mem_singleton _⟩
  · intro i y hy z hz
    have he : α y+β y = α z+β z := (mem_singleton_iff.mp hy.2).trans (mem_singleton_iff.mp hz.2).symm
    rcases le_total (x y) (x z) with hl|hr
    · obtain ⟨ha,hb⟩ := hMono y hy.1 z hz.1 hl
      exact pair_keys_eq (cellIndex_mono hW.le ha) (cellIndex_mono hW.le hb) he
    · obtain ⟨ha,hb⟩ := hMono z hz.1 y hy.1 hr
      obtain ⟨ea,eb⟩ := pair_keys_eq (cellIndex_mono hW.le ha) (cellIndex_mono hW.le hb) he.symm
      exact ⟨ea.symm,eb.symm⟩

end
end SKSharp.UpperFlank
