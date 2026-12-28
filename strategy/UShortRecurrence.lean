module
public import History
public import UShortIteration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.History

def listAbs {T : Type*} [MeasurableSpace T] (χ : Measure T) (f : T → ℝ) : ℝ :=
  ∫ z,|f z| ∂χ

theorem listAbs_nonneg {T : Type*} [MeasurableSpace T] (χ : Measure T) (f : T → ℝ) :
    0 ≤ listAbs χ f := integral_nonneg fun _ => abs_nonneg _

theorem listAbs_sub {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (hf : Integrable f χ) (hg : Integrable g χ) :
    listAbs χ (f-g) ≤ listAbs χ f + listAbs χ g := by
  unfold listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_sub (f z) (g z))

theorem signed_history_abs {T : Type*} [MeasurableSpace T] (χ : Measure T)
    (Z : Word → T → ℝ) (j : ℕ) {P : ℝ}
    (h : ∀ w : Word, w.length=j → Integrable (Z w) χ ∧ listAbs χ (Z w) ≤ P) :
    Integrable (combine j Z) χ ∧ listAbs χ (combine j Z) ≤ (2:ℝ)^j*P := by
  apply History.price (Q:=fun f r => Integrable f χ ∧ listAbs χ f ≤ r)
  · intro f g p q hf hg
    exact ⟨hf.1.sub hg.1,(listAbs_sub hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩
  · exact h

theorem combine_aeeq {T : Type*} [MeasurableSpace T] (χ : Measure T)
    (U V : Word → T → ℝ) (j : ℕ)
    (h : ∀ w : Word, w.length=j → U w =ᵐ[χ] V w) :
    combine j U =ᵐ[χ] combine j V := by
  induction j generalizing U V with
  | zero => exact h [] rfl
  | succ j ih =>
    apply ih
    intro s hs
    exact (h (true::s) (by simp [hs])).sub (h (false::s) (by simp [hs]))

theorem combine_linear {T : Type*} (j : ℕ) (D E : Word → T → ℝ) (δ : T → ℝ) :
    combine j (fun w z => δ z*D w z+E w z) =
      fun z => δ z*combine j D z+combine j E z := by
  induction j generalizing D E with
  | zero => rfl
  | succ j ih =>
    have he : split (fun w z => δ z*D w z+E w z) =
        fun w z => δ z*split D w z+split E w z := by
      funext w z
      simp only [split,Pi.sub_apply]
      ring
    simp only [combine,he]
    exact ih (split D) (split E)

set_option maxHeartbeats 1100000 in
theorem signed_history_short_step {T : Type*} [MeasurableSpace T] (χ : Measure T)
    (Z D E : Word → T → ℝ) (δ : T → ℝ) {a h W P Q : ℝ}
    (hh : 0 < h) (hW : 0 ≤ W) (ha : |a| ≤ 2) (j : ℕ)
    (hδ : ∀ᵐ z ∂χ, h ≤ δ z)
    (hZi : Integrable (combine (j+1) Z) χ)
    (hD : ∀ w : Word, w.length=j → Integrable (D w) χ ∧ listAbs χ (D w) ≤ P)
    (hE : ∀ w : Word, w.length=j → Integrable (E w) χ ∧ listAbs χ (E w) ≤ Q)
    (hEq : ∀ w : Word, w.length=j → ∀ᵐ z ∂χ,
      δ z*Z w z+a*W*split Z w z = δ z*D w z+E w z) :
    listAbs χ (combine j Z) ≤ (2:ℝ)^j*(P+Q/h)+(2*W/h)*listAbs χ (combine (j+1) Z) := by
  have hA := combine_aeeq χ
    (fun w z => δ z*Z w z+(a*W)*split Z w z)
    (fun w z => δ z*D w z+E w z) j hEq
  have hRowL := History.row j Z δ (fun _ => a*W)
  rw [hRowL,combine_linear] at hA
  obtain ⟨hDi,hD'⟩ := signed_history_abs χ D j hD
  obtain ⟨hEi,hE'⟩ := signed_history_abs χ E j hE
  have hInt : Integrable (fun z => |combine j D z|+(1/h)*|combine j E z|+
      (2*W/h)*|combine (j+1) Z z|) χ :=
    (hDi.abs.add (hEi.abs.const_mul _)).add (hZi.abs.const_mul _)
  unfold listAbs
  calc
    _ ≤ ∫ z,|combine j D z|+(1/h)*|combine j E z|+(2*W/h)*|combine (j+1) Z z| ∂χ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hInt
      filter_upwards [hδ,hA] with z hz he
      have hδ' := hh.trans_le hz
      have hzEq : combine j Z z = combine j D z+combine j E z/δ z-
          ((a*W)/δ z)*combine (j+1) Z z := by
        apply (mul_left_cancel₀ hδ'.ne')
        have he' : δ z*combine j Z z+a*W*combine (j+1) Z z =
            δ z*combine j D z+combine j E z := he
        field_simp [hδ'.ne']
        linarith only [he']
      rw [hzEq]
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp only [abs_div,abs_mul,abs_of_nonneg hW,abs_of_pos hδ',one_div_mul_eq_div]
      apply add_le_add
      · exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hh hz)
      · exact mul_le_mul_of_nonneg_right
          (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ha hW) hh hz) (abs_nonneg _)
    _ = listAbs χ (combine j D)+(1/h)*listAbs χ (combine j E)+(2*W/h)*listAbs χ (combine (j+1) Z) := by
      let f (z : T) := |combine j D z|
      let g (z : T) := (1/h)*|combine j E z|
      let k (z : T) := (2*W/h)*|combine (j+1) Z z|
      have hf : Integrable f χ := hDi.abs
      have hg : Integrable g χ := hEi.abs.const_mul _
      have hk : Integrable k χ := hZi.abs.const_mul _
      calc
        _ = (∫ z,f z+g z ∂χ)+∫ z,k z ∂χ := integral_add (hf.add hg) hk
        _ = (∫ z,f z ∂χ)+(∫ z,g z ∂χ)+∫ z,k z ∂χ :=
          congrArg (fun x : ℝ => x+∫ z,k z ∂χ) (integral_add hf hg)
        _ = _ := by simp only [f,g,k,listAbs,integral_const_mul]
    _ ≤ _ := (add_le_add (add_le_add hD' (mul_le_mul_of_nonneg_left hE' (by positivity))) le_rfl).trans_eq
      (by unfold listAbs; ring)

end
end SKSharp.UpperFlank
