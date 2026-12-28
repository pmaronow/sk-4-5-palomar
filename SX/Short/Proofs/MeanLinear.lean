module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem meanLinear_nonneg {T : Type*} [MeasurableSpace T] (χ : Measure T)
    (f : T → ℝ) : 0 ≤ SKSharp.UpperFlank.listAbs χ f :=
  integral_nonneg fun _ => abs_nonneg _

private theorem meanLinear_mono {T : Type*} [MeasurableSpace T] {μ ν : Measure T}
    (hle : μ ≤ ν) {f : T → ℝ} (hf : Integrable f ν) :
    SKSharp.UpperFlank.listAbs μ f ≤ SKSharp.UpperFlank.listAbs ν f := by
  unfold SKSharp.UpperFlank.listAbs
  exact integral_mono_measure hle (Eventually.of_forall fun _ => abs_nonneg _) hf.abs

private theorem meanLinear_combo {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {M V : T → ℝ} {b : ℝ} (hM : Integrable M μ) (hV : Integrable V μ) :
    Integrable (fun p => -(M p) - b * V p) μ ∧
      SKSharp.UpperFlank.listAbs μ (fun p => -(M p) - b * V p) ≤
        SKSharp.UpperFlank.listAbs μ M + |b| * SKSharp.UpperFlank.listAbs μ V := by
  refine ⟨(hM.neg).sub (hV.const_mul b), ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  have hpt : ∀ p, |-(M p) - b * V p| ≤ |M p| + |b| * |V p| := fun p => by
    calc |-(M p) - b * V p| ≤ |-(M p)| + |-(b * V p)| := by
          rw [sub_eq_add_neg]
          exact abs_add_le _ _
      _ = |M p| + |b| * |V p| := by rw [abs_neg, abs_neg, abs_mul]
  have hI : Integrable (fun p => |M p| + |b| * |V p|) μ :=
    hM.abs.add (hV.abs.const_mul |b|)
  calc ∫ p, |-(M p) - b * V p| ∂μ ≤ ∫ p, (|M p| + |b| * |V p|) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hI
          (Eventually.of_forall hpt)
    _ = ∫ p, |M p| ∂μ + |b| * ∫ p, |V p| ∂μ := by
        rw [integral_add hM.abs (hV.abs.const_mul |b|), integral_const_mul]

private theorem meanLinear_slice {s n} {x : SKSharp.ShortCase s n}
    (y : SKSharp.Mean.Slice x) : y.μ ≤ x.η₀ :=
  (SKSharp.UpperFlank.shortMeanSelected_dom _ _ _ _ _).trans y.caps.sub

public theorem MeanLinear : SKSharp.Mean.LinearStatement := by
  intro s n x f y k hseed hmixed
  unfold SKSharp.ShortBill at hmixed ⊢
  obtain ⟨hMi, hMl⟩ := hmixed

  obtain ⟨R, E, L₁, L₂, E₀, E₁, E₂, E₃, E₄, ha, -, -, -, -, -, -, -, -, hInt, -, -, -, -, -⟩ :=
    hseed
  have hV := hInt [] (by simp)
  rw [ha] at hV
  have hlev : y.μ ≤ x.η₀ := meanLinear_slice y
  have hMy : Integrable f.meanMixed y.μ := hMi.mono_measure hlev

  have hid : f.meanL = fun p =>
      -(f.meanMixed p) - (SKSharp.blend x.D * x.W) * f.meanValue p := by
    funext p
    unfold SKSharp.ShortFrame.meanL SKSharp.ShortFrame.meanMixed
    ring
  rw [hid]

  have hρ : 0 < x.D.ρ := f.ht.1
  have hbl := SKSharp.blendRange x.D hρ
  have hblabs : |SKSharp.blend x.D| ≤ 1 := abs_le.2 ⟨by linarith [hbl.1], hbl.2.le⟩
  have hr : 0 ≤ x.r := (SKSharp.radius_pos x.D.positiveSize).le
  have hA : 0 ≤ x.A := zero_le_one.trans x.one
  have hW : 0 ≤ x.W := by
    show 0 ≤ SKSharp.UpperFlank.width x.r x.A
    unfold SKSharp.UpperFlank.width
    exact mul_nonneg hr (Real.rpow_nonneg hA _)
  have hb : |SKSharp.blend x.D * x.W| ≤ x.W := by
    rw [abs_mul, abs_of_nonneg hW]
    exact mul_le_of_le_one_left hW hblabs
  obtain ⟨hint, hbd⟩ := meanLinear_combo (b := SKSharp.blend x.D * x.W) hMy hV
  refine ⟨hint, hbd.trans ?_⟩
  have h1 : SKSharp.UpperFlank.listAbs y.μ f.meanMixed ≤
      SKSharp.UpperFlank.listAbs x.η₀ f.meanMixed := meanLinear_mono hlev hMi
  have h2 : |SKSharp.blend x.D * x.W| * SKSharp.UpperFlank.listAbs y.μ f.meanValue ≤
      x.W * SKSharp.UpperFlank.listAbs y.μ f.meanValue :=
    mul_le_mul_of_nonneg_right hb (meanLinear_nonneg _ _)
  linarith

end SKSharp.Short.Proofs
