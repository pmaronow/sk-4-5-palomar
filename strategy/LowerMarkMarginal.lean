module
public import LowerSignedBudget

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerFork
noncomputable section
open SKSharp.Path

def translatedMark (u : ℝ) (x : ℝ) : Level := level (x+u)

theorem translatedMark_measurable (u : ℝ) : Measurable (translatedMark u) :=
  continuous_projIcc.measurable.comp (measurable_id.add_const u)

theorem translatedMark_val {u x : ℝ} (hx : x+u ∈ Icc (0:ℝ) 1) :
    (translatedMark u x:ℝ) = x+u :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

theorem translatedMark_length {χ : Measure ℝ} {u a c : ℝ}
    (hχ : χ ≤ volume) (ha : 0 ≤ a) (hc : c ≤ 1)
    (hs : ∀ᵐ x ∂χ, x+u ∈ Ioc a c) :
    χ.map (fun x => (translatedMark u x:ℝ)) ≤ volume.restrict (Ioc a c) := by
  have hm : Measurable (fun x : ℝ => x+u) := measurable_id.add_const u
  have he : (fun x => (translatedMark u x:ℝ)) =ᵐ[χ] fun x => x+u :=
    hs.mono fun _ hx => translatedMark_val ⟨ha.trans hx.1.le,hx.2.trans hc⟩
  rw [Measure.map_congr he]
  have h : χ.map (fun x => x+u) ≤ volume :=
    (Measure.map_mono hχ hm).trans_eq (map_add_right_eq_self volume u)
  have hs' : ∀ᵐ x ∂χ.map (fun x => x+u), x ∈ Ioc a c :=
    (ae_map_iff hm.aemeasurable measurableSet_Ioc).mpr hs
  exact (Measure.restrict_eq_self_of_ae_mem hs').ge.trans
    (Measure.restrict_mono le_rfl h)

theorem free_dom_of_lower_density {D : Trial} {μ : Measure Level} {a c k : ℝ}
    (hk : 0 < k) (hμ : μ.map (Subtype.val : Level → ℝ) ≤ volume.restrict (Ioc a c))
    (hν : ENNReal.ofReal k • volume.restrict (Ioc a c) ≤
      (freeMeasure D).map (Subtype.val : Level → ℝ)) :
    μ ≤ ENNReal.ofReal (k⁻¹) • freeMeasure D := by
  have hk' : ENNReal.ofReal (k⁻¹) * ENNReal.ofReal k = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le),inv_mul_cancel₀ hk.ne',ENNReal.ofReal_one]
  have h := smul_le_smul_left (ENNReal.ofReal (k⁻¹)) hν
  have heq : (ENNReal.ofReal (k⁻¹) • freeMeasure D).map (Subtype.val : Level → ℝ) =
      ENNReal.ofReal (k⁻¹) • (freeMeasure D).map (Subtype.val : Level → ℝ) :=
    Measure.map_smul _ measurable_subtype_coe.aemeasurable
  rw [smul_smul,hk',one_smul,← heq] at h
  have hm := hμ.trans h
  have hc := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))
  intro s
  have hs := hm ((Subtype.val : Level → ℝ) '' s)
  rwa [hc.map_apply,hc.map_apply,Set.preimage_image_eq _ Subtype.coe_injective] at hs

theorem signed_free_lower_density {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k : ℝ, 0 < k ∧ ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
      Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
      Formula D.profile (J.spreadCDF D.s R) l L δ s →
      D.s ≤ k*J.a → ∀ {a c : ℝ}, J.a ≤ a → a ≤ c → c ≤ J.c →
      ENNReal.ofReal (k/2) • volume.restrict (Ioc a c) ≤
        (freeMeasure D).map (Subtype.val : Level → ℝ) := by
  obtain ⟨k,K,hk,hK,h⟩ := LowerDensity.signed_bounds hβ J
  refine ⟨k,hk,?_⟩
  intro D ι l B M L δ R d s hs hFloor a c ha hac hc
  have ha' := J.start.trans_le ha
  have hc' := hc.trans d.top
  have hlo : D.s/k ≤ a := ((div_le_iff₀ hk).mpr (by
    simpa only [mul_comm] using hFloor)).trans ha
  have hsub := Icc_subset_Icc hlo hc'
  have hrange : Icc a c ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc ha'.le (hc.trans (J.interior.trans J.top.2).le)
  have hA : ContinuousOn (cdf D) (Icc a c) :=
    ((J.spreadCont d.hot D.s R).add (tapsCont l L δ s)).continuousOn.congr
      (fun x hx => hs x (hrange hx))
  have hD := (LowerDensity.freeReal_sandwich D ha' hac (half_pos hk).le hK.le hA
    (fun x hx y hy hxy => (h d s hs).2 x (hsub hx) y (hsub hy) hxy)).1
  exact hD.trans Measure.restrict_le_self

end
end SKSharp.LowerFork
