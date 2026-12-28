module
public import LowerChainWindows

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

theorem signed_free_density {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      ∀ {n : ℕ} {l : Fin n → ℝ} {D : Trial} {B M L δ R : ℝ}, Design D J l B M L δ R →
        ∀ {v : Fin n → Bool}, Formula D.profile (J.spreadCDF D.s R) l L δ v →
        ∀ {a b : ℝ}, 0 < a → a ≤ b → D.s/k ≤ a → b ≤ J.q-R →
        ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict (Ioc a b) ≤
          ENNReal.ofReal K • volume.restrict (Ioc a b) := by
  obtain ⟨k,K,hk,hK,hs⟩ := LowerDensity.signed_bounds hβ J
  refine ⟨k,K,hk,hK,?_⟩
  intro n l D B M L δ R d v hv a b ha hab hf hb
  have hsub : Icc a b ⊆ Icc (D.s/k) (J.q-R) := Icc_subset_Icc hf hb
  have hsub' : Icc a b ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc ha.le (hb.trans ((sub_le_self _ d.spread.le).trans J.top.2.le))
  have hc : ContinuousOn (cdf D) (Icc a b) :=
    ((J.spreadCont d.hot D.s R).add (tapsCont l L δ v)).continuousOn.congr
      (fun x hx => hv x (hsub' hx))
  exact (LowerDensity.freeReal_sandwich D ha hab (half_pos hk).le hK.le hc
    (fun x hx y hy hxy => (hs d v hv).2 x (hsub hx) y (hsub hy) hxy)).2

theorem interval_mass_of_density {D : Trial} {a b C x y : ℝ} (hC : 0 ≤ C)
    (hd : ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict (Ioc a b) ≤
      ENNReal.ofReal C • volume.restrict (Ioc a b))
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    (freeMeasure D).real {q : Level | (q:ℝ) ∈ Ioc x y} ≤ C*(y-x) := by
  have hsub : Ioc x y ⊆ Ioc a b := Ioc_subset_Ioc hx hy
  have h := hd (Ioc x y)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub,
    Measure.map_apply measurable_subtype_coe measurableSet_Ioc,Real.volume_Ioc,
    ← ENNReal.ofReal_mul hC] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hxy)))

theorem open_interval_mass_of_density {D : Trial} {a b C x y : ℝ} (hC : 0 ≤ C)
    (hd : ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict (Ioc a b) ≤
      ENNReal.ofReal C • volume.restrict (Ioc a b))
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    (freeMeasure D).real {q : Level | (q:ℝ) ∈ Ioo x y} ≤ C*(y-x) := by
  have hf : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hsub : {q : Level | (q:ℝ) ∈ Ioo x y} ⊆ {q : Level | (q:ℝ) ∈ Ioc x y} :=
    fun _ hq => Ioo_subset_Ioc_self hq
  exact (measureReal_mono hsub).trans (interval_mass_of_density hC hd hx hy hxy)

end
end SKSharp.LowerChain
