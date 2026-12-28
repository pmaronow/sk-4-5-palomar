module
public import SKUpper.Statements.II.RestrictedWindows
public import SKUpper.Statements.II.MomentWindowGoals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SKUpper

namespace MeanBinTailsDeps

def below (η : Measure Level) (x : ℝ) : ℝ := η.real {q : Level | (q : ℝ) ≤ x}

lemma measurableSet_levelLe (x : ℝ) : MeasurableSet {q : Level | (q : ℝ) ≤ x} :=
  measurable_subtype_coe measurableSet_Iic

def cand (η : Measure Level) (u : ℝ) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ u ≤ below η x}

lemma cand_anti (η : Measure Level) {u v : ℝ} (h : u ≤ v) :
    cand η v ⊆ cand η u := fun _ hx => ⟨hx.1, h.trans hx.2⟩

lemma below_mono (η : Measure Level) [IsFiniteMeasure η] {x y : ℝ} (h : x ≤ y) :
    below η x ≤ below η y :=
  measureReal_mono (fun q (hq : (q : ℝ) ≤ x) => show (q : ℝ) ≤ y from hq.trans h)

lemma below_one (η : Measure Level) : below η 1 = η.real univ := by
  unfold below
  exact congrArg η.real (Set.eq_univ_of_forall fun q : Level => (q.2.2 : (q : ℝ) ≤ 1))

lemma cand_nonempty (η : Measure Level) {u : ℝ} (hu : u ≤ η.real univ) :
    (cand η u).Nonempty :=
  ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by rw [below_one]; exact hu⟩⟩

lemma cand_bdd (η : Measure Level) (u : ℝ) : BddBelow (cand η u) :=
  ⟨0, fun _ hx => hx.1.1⟩

lemma cand_sInf_mem {η : Measure Level} {u : ℝ} (hu : u ≤ η.real univ) :
    sInf (cand η u) ∈ Icc (0:ℝ) 1 := by
  obtain ⟨x0, hx0⟩ := cand_nonempty η hu
  exact ⟨le_csInf (cand_nonempty η hu) (fun _ hx => hx.1.1),
    (csInf_le (cand_bdd η u) hx0).trans hx0.1.2⟩

lemma below_sInf_ge (η : Measure Level) [IsFiniteMeasure η] {u : ℝ}
    (hu : u ≤ η.real univ) : u ≤ below η (sInf (cand η u)) := by
  have hne := cand_nonempty η hu
  have key : ∀ n : ℕ, u ≤ below η (sInf (cand η u) + 1 / ((n:ℝ) + 1)) := by
    intro n
    have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hpos)
    exact hxS.2.trans (below_mono η hxlt.le)
  let A : ℕ → Set Level := fun n => {q : Level | (q : ℝ) ≤ sInf (cand η u) + 1 / ((n:ℝ) + 1)}
  have hA_meas : ∀ n, NullMeasurableSet (A n) η :=
    fun n => (measurableSet_levelLe _).nullMeasurableSet
  have hA_anti : Antitone A := by
    intro m n hmn q hq
    have h1 : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (m:ℝ) ≤ n := by exact_mod_cast hmn
        linarith)
    show (q : ℝ) ≤ sInf (cand η u) + 1 / ((m:ℝ) + 1)
    have hq' : (q : ℝ) ≤ sInf (cand η u) + 1 / ((n:ℝ) + 1) := hq
    linarith
  have hA_iInter : (⋂ n, A n) = {q : Level | (q : ℝ) ≤ sInf (cand η u)} := by
    ext q
    simp only [A, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      by_contra hq
      have hq' : sInf (cand η u) < (q : ℝ) := lt_of_not_ge hq
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq')
      have := h n
      linarith
    · intro h n
      have : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := η) (s := A) hA_meas hA_anti
    ⟨0, measure_ne_top η _⟩
  rw [hA_iInter] at ht
  have hge : ENNReal.ofReal u ≤ η {q : Level | (q : ℝ) ≤ sInf (cand η u)} := by
    refine ge_of_tendsto' ht (fun n => ?_)
    show ENNReal.ofReal u ≤ η (A n)
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact key n
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hge

lemma restrictedQuantile_eq_sInf (η : Measure Level) {u : ℝ} (hu : u ≤ η.real univ) :
    ((restrictedQuantile η u : Level) : ℝ) = sInf (cand η u) := by
  unfold restrictedQuantile
  exact congrArg Subtype.val (projIcc_of_mem _ (cand_sInf_mem hu))

lemma restrictedQuantile_le_iff (η : Measure Level) [IsFiniteMeasure η] {u : ℝ}
    (hu : u ≤ η.real univ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((restrictedQuantile η u : Level) : ℝ) ≤ x ↔ u ≤ below η x := by
  rw [restrictedQuantile_eq_sInf η hu]
  constructor
  · intro hsx
    exact (below_sInf_ge η hu).trans (below_mono η hsx)
  · intro hux
    exact csInf_le (cand_bdd η u) ⟨hx, hux⟩

lemma cand_empty_of_lt (η : Measure Level) [IsFiniteMeasure η] {u : ℝ}
    (hu : η.real univ < u) : cand η u = ∅ := by
  ext x
  constructor
  · rintro ⟨hx, hux⟩
    have h1 : below η x ≤ η.real univ := by
      rw [← below_one η]
      exact below_mono η hx.2
    linarith
  · intro h
    simp at h

def capQ (η : Measure Level) (u : ℝ) : ℝ := sInf (cand η (min u (η.real univ)))

lemma capQ_mono (η : Measure Level) [IsFiniteMeasure η] : Monotone (capQ η) := by
  intro u v huv
  unfold capQ
  exact csInf_le_csInf (cand_bdd η _) (cand_nonempty η (min_le_right _ _))
    (cand_anti η (min_le_min_right _ huv))

lemma restrictedQuantile_eq_ite (η : Measure Level) [IsFiniteMeasure η] (u : ℝ) :
    restrictedQuantile η u =
      if u ≤ η.real univ then projIcc 0 1 zero_le_one (capQ η u)
      else projIcc 0 1 zero_le_one 0 := by
  split_ifs with hu
  · show projIcc 0 1 _ (sInf (cand η u)) = projIcc 0 1 _ (sInf (cand η (min u (η.real univ))))
    rw [min_eq_left hu]
  · show projIcc 0 1 _ (sInf (cand η u)) = projIcc 0 1 _ 0
    rw [cand_empty_of_lt η (not_le.mp hu), Real.sInf_empty]

lemma measurable_restrictedQuantile (η : Measure Level) [IsFiniteMeasure η] :
    Measurable (restrictedQuantile η) := by
  rw [funext (restrictedQuantile_eq_ite η)]
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  exact (continuous_projIcc.measurable).comp (capQ_mono η).measurable

lemma volume_Ioo_inter_Iic {m f : ℝ} (hfm : f ≤ m) :
    volume (Ioo 0 m ∩ Iic f) = ENNReal.ofReal f := by
  rcases hfm.lt_or_eq with hlt | heq
  · have hset : Ioo 0 m ∩ Iic f = Ioc 0 f := by
      ext u
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [hset, Real.volume_Ioc, sub_zero]
  · have hsub : Ioo 0 m ⊆ Iic m := fun u hu => (hu.2.le : u ≤ m)
    rw [heq, inter_eq_left.mpr hsub, Real.volume_Ioo, sub_zero]

lemma map_restrict_eq (η : Measure Level) [IsFiniteMeasure η] (m : ℝ)
    (hm : m = η.real univ) :
    (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η := by
  subst hm
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 (η.real univ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_restrictedQuantile η) measurableSet_Iic,
    Measure.restrict_apply (measurable_restrictedQuantile η measurableSet_Iic)]
  have hx : ((x : Level) : ℝ) ∈ Icc (0:ℝ) 1 := x.2
  have hset : restrictedQuantile η ⁻¹' Iic x ∩ Ioo 0 (η.real univ) =
      Iic (below η x) ∩ Ioo 0 (η.real univ) := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hu : u ≤ η.real univ := h2.2.le
      exact (restrictedQuantile_le_iff η hu hx).mp (Subtype.coe_le_coe.mpr h1)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hu : u ≤ η.real univ := h2.2.le
      exact Subtype.coe_le_coe.mp ((restrictedQuantile_le_iff η hu hx).mpr h1)
  have hle : below η x ≤ η.real univ := by
    rw [← below_one η]
    exact below_mono η hx.2
  rw [hset, inter_comm, volume_Ioo_inter_Iic hle]
  have hIic : (Iic x : Set Level) = {q : Level | (q : ℝ) ≤ x} := by
    ext q
    exact Subtype.coe_le_coe.symm
  rw [hIic]
  unfold below
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma ae_quantile_iff (η : Measure Level) [IsFiniteMeasure η] {m : ℝ}
    (hmap : (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η)
    (p : Level → Prop) (hp : MeasurableSet {q | p q}) :
    (∀ᵐ q ∂η, p q) ↔ ∀ᵐ u ∂(volume.restrict (Ioo 0 m)), p (restrictedQuantile η u) := by
  have h := ae_map_iff (μ := volume.restrict (Ioo 0 m)) (measurable_restrictedQuantile η).aemeasurable hp
  rw [hmap] at h
  exact h

lemma integral_eq_restrict (η : Measure Level) [IsFiniteMeasure η] {m : ℝ}
    (hmap : (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η)
    (g : Level → ℝ) (hg : Integrable g η) :
    ∫ q, g q ∂η = ∫ u in Ioo 0 m, g (restrictedQuantile η u) := by
  have h := integral_map (μ := volume.restrict (Ioo 0 m))
    (measurable_restrictedQuantile η).aemeasurable (f := g)
    (by rw [hmap]; exact hg.aestronglyMeasurable)
  rw [hmap] at h
  exact h

lemma integrable_comp_restrict (η : Measure Level) [IsFiniteMeasure η] {m : ℝ}
    (hmap : (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η)
    (g : Level → ℝ) (hg : Integrable g η) :
    Integrable (fun u => g (restrictedQuantile η u)) (volume.restrict (Ioo 0 m)) := by
  have hg' : AEStronglyMeasurable g ((volume.restrict (Ioo 0 m)).map (restrictedQuantile η)) := by
    rw [hmap]
    exact hg.aestronglyMeasurable
  have h := (integrable_map_measure hg' (measurable_restrictedQuantile η).aemeasurable).mp
    (by rw [hmap]; exact hg)
  exact h

lemma integral_le_of_pointwise (η : Measure Level) [IsFiniteMeasure η] {m : ℝ}
    (hmap : (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η)
    (h : ℝ → ℝ) (hh : Integrable h (volume.restrict (Ioo 0 m))) (B : ℝ) (hB : 0 ≤ B)
    (hhB : ∫ u in Ioo 0 m, h u ≤ B) (g : Level → ℝ)
    (hgae : ∀ᵐ u ∂(volume.restrict (Ioo 0 m)), g (restrictedQuantile η u) ≤ h u) :
    ∫ q, g q ∂η ≤ B := by
  by_cases hg : Integrable g η
  · rw [integral_eq_restrict η hmap g hg]
    exact (integral_mono_ae (integrable_comp_restrict η hmap g hg) hh hgae).trans hhB
  · rw [integral_undef hg]
    exact hB

lemma integral_Ioo_reflect (f : ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∫ u in Ioo 0 m, f (m - u) = ∫ u in Ioo 0 m, f u := by
  have h1 : ∀ g : ℝ → ℝ, ∫ u in Ioo 0 m, g u = ∫ u in (0:ℝ)..m, g u := fun g => by
    rw [intervalIntegral.integral_of_le hm, integral_Ioc_eq_integral_Ioo]
  rw [h1, h1, intervalIntegral.integral_comp_sub_left f m]
  simp

lemma integral_min_inv_le {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∫ t in (0:ℝ)..m, min 1 (K / t) ≤ K * (1 + max 0 (Real.log (m / K))) := by
  have hI : IntervalIntegrable (fun t : ℝ => min 1 (K / t)) volume 0 m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
    · exact (measurable_const.min (measurable_const.div measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (div_nonneg hK.le ht0.le))]
      exact min_le_left _ _
  by_cases hKm : m ≤ K
  · have h1 : ∫ t in (0:ℝ)..m, min 1 (K / t) ≤ ∫ t in (0:ℝ)..m, (1:ℝ) :=
      intervalIntegral.integral_mono_on hm.le hI intervalIntegrable_const
        (fun t _ => min_le_left _ _)
    have h2 : ∫ t in (0:ℝ)..m, (1:ℝ) = m := by simp
    have h3 : 0 ≤ max 0 (Real.log (m / K)) := le_max_left _ _
    calc ∫ t in (0:ℝ)..m, min 1 (K / t) ≤ ∫ t in (0:ℝ)..m, (1:ℝ) := h1
      _ = m := h2
      _ ≤ K := hKm
      _ ≤ K * (1 + max 0 (Real.log (m / K))) := le_mul_of_one_le_right hK.le (by linarith)
  · replace hKm : K < m := lt_of_not_ge hKm
    have hKpos : (0:ℝ) < K := hK
    have hsub2 : uIcc K m ⊆ uIcc 0 m := by
      intro t ht
      rw [uIcc_of_le hKm.le] at ht
      rw [uIcc_of_le hm.le]
      exact ⟨hK.le.trans ht.1, ht.2⟩
    have hI1 : IntervalIntegrable (fun t : ℝ => min 1 (K / t)) volume 0 K :=
      hI.mono_set (by
        intro t ht
        rw [uIcc_of_le hK.le] at ht
        rw [uIcc_of_le hm.le]
        exact ⟨ht.1, ht.2.trans hKm.le⟩)
    have hI2 : IntervalIntegrable (fun t : ℝ => min 1 (K / t)) volume K m :=
      hI.mono_set hsub2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have hA : ∫ t in (0:ℝ)..K, min 1 (K / t) ≤ K := by
      have h1 : ∫ t in (0:ℝ)..K, min 1 (K / t) ≤ ∫ t in (0:ℝ)..K, (1:ℝ) :=
        intervalIntegral.integral_mono_on hK.le hI1 intervalIntegrable_const
          (fun t _ => min_le_left _ _)
      have h2 : ∫ t in (0:ℝ)..K, (1:ℝ) = K := by simp
      linarith
    have hcont : ContinuousOn (fun t : ℝ => K * t⁻¹) (uIcc K m) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro t ht
      have : (0:ℝ) < t := by
        rw [uIcc_of_le hKm.le] at ht
        exact lt_of_lt_of_le hKpos ht.1
      exact this.ne'
    have hI3 : IntervalIntegrable (fun t : ℝ => K * t⁻¹) volume K m :=
      hcont.intervalIntegrable
    have hB : ∫ t in K..m, min 1 (K / t) ≤ K * Real.log (m / K) := by
      have hle : ∫ t in K..m, min 1 (K / t) ≤ ∫ t in K..m, K * t⁻¹ :=
        intervalIntegral.integral_mono_on hKm.le hI2 hI3
          (fun t _ => (min_le_right _ _).trans (le_of_eq (div_eq_mul_inv _ _)))
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hKpos hm] at hle
      exact hle
    have hlog : K * Real.log (m / K) ≤ K * max 0 (Real.log (m / K)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le
    rw [← hsplit]
    nlinarith

lemma setIntegral_Ioo_eq_interval (f : ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∫ u in Ioo 0 m, f u = ∫ u in (0:ℝ)..m, f u := by
  rw [intervalIntegral.integral_of_le hm, integral_Ioc_eq_integral_Ioo]

lemma integral_min_Ioo {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∫ u in Ioo 0 m, min 1 (K / u) ≤ K * (1 + max 0 (Real.log (m / K))) := by
  rw [setIntegral_Ioo_eq_interval (fun u => min 1 (K / u)) hm.le]
  exact integral_min_inv_le hK hm

lemma integrable_of_bounded_Ioo {f : ℝ → ℝ} (hf : Measurable f) (m : ℝ)
    (h : ∀ u ∈ Ioo 0 m, 0 ≤ f u ∧ f u ≤ 1) :
    Integrable f (volume.restrict (Ioo 0 m)) := by
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [(h u hu).1]
  · linarith [(h u hu).2]

theorem upperTail_from_windowComparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X S : Ω → ℝ) (hX : Measurable X)
    (hXL : MemLp X 2 P) (hSL : MemLp S 2 P)
    (d θ : ℝ) (hθ : 0 < θ) (hd : d ≤ θ / 2)
    (hcomp : X ≤ᵐ[P] fun z => d + S z) :
    (∫ z, {z | θ < X z}.indicator (fun z => X z ^ 2) z ∂P) ≤
      4 * (∫ z, S z ^ 2 ∂P) := by
  have hcomp' : X ≤ᵐ[P] fun z => d + 2 * (S z / 2) := by
    filter_upwards [hcomp] with z hz
    have he : 2 * (S z / 2) = S z := by ring
    rw [he]
    exact hz
  have hSL' : MemLp (fun z => S z / 2) 2 P := by
    convert hSL.const_mul (1 / 2) using 1 <;> ext z <;> ring
  have h := FourPapersCommon.upper_square_tail_bound P X (fun z => S z / 2)
    hX hXL hSL' d θ hθ hd hcomp'
  have hscale : (∫ z, (S z / 2) ^ 2 ∂P) =
      (1 / 4 : ℝ) * (∫ z, S z ^ 2 ∂P) := by
    have heq : (fun z => (S z / 2) ^ 2) = fun z => (1 / 4 : ℝ) * S z ^ 2 := by
      funext z
      ring
    rw [heq, integral_const_mul]
  rw [hscale] at h
  nlinarith

theorem lowerTail_from_windowComparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X S : Ω → ℝ) (hX : Measurable X)
    (hXL : MemLp X 2 P) (hSL : MemLp S 2 P)
    (d θ : ℝ) (hθ : 0 < θ) (hd : -θ / 2 ≤ d)
    (hcomp : (fun z => d + S z) ≤ᵐ[P] X) :
    (∫ z, {z | X z < -θ}.indicator (fun z => X z ^ 2) z ∂P) ≤
      4 * (∫ z, S z ^ 2 ∂P) := by
  have hcomp' : (fun z => d + 2 * (S z / 2)) ≤ᵐ[P] X := by
    filter_upwards [hcomp] with z hz
    have he : 2 * (S z / 2) = S z := by ring
    rw [he]
    exact hz
  have hSL' : MemLp (fun z => S z / 2) 2 P := by
    convert hSL.const_mul (1 / 2) using 1 <;> ext z <;> ring
  have h := FourPapersCommon.lower_square_tail_bound P X (fun z => S z / 2)
    hX hXL hSL' d θ hθ hd hcomp'
  have hscale : (∫ z, (S z / 2) ^ 2 ∂P) =
      (1 / 4 : ℝ) * (∫ z, S z ^ 2 ∂P) := by
    have heq : (fun z => (S z / 2) ^ 2) = fun z => (1 / 4 : ℝ) * S z ^ 2 := by
      funext z
      ring
    rw [heq, integral_const_mul]
  rw [hscale] at h
  nlinarith

lemma upper_set_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X S : Ω → ℝ) (hX : Measurable X) (hXL : MemLp X 2 P) (hSL : MemLp S 2 P)
    (d y : ℝ) (hy : 0 < y) (hd : d ≤ y / 2) (hcomp : X ≤ᵐ[P] fun z => d + S z) :
    ∫ z in {z | y < X z}, X z ^ 2 ∂P ≤ 4 * ∫ z, S z ^ 2 ∂P := by
  rw [← integral_indicator (measurableSet_lt measurable_const hX)]
  exact upperTail_from_windowComparison P X S hX hXL hSL d y hy hd hcomp

lemma lower_set_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X S : Ω → ℝ) (hX : Measurable X) (hXL : MemLp X 2 P) (hSL : MemLp S 2 P)
    (d y : ℝ) (hy : 0 < y) (hd : -y / 2 ≤ d) (hcomp : (fun z => d + S z) ≤ᵐ[P] X) :
    ∫ z in {z | X z < -y}, X z ^ 2 ∂P ≤ 4 * ∫ z, S z ^ 2 ∂P := by
  rw [← integral_indicator (measurableSet_lt hX measurable_const)]
  exact lowerTail_from_windowComparison P X S hX hXL hSL d y hy hd hcomp

lemma setIntegral_sq_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hb : ∀ z, |X z| ≤ 1) (S : Set Ω) :
    ∫ z in S, X z ^ 2 ∂P ≤ 1 := by
  have hsq : ∀ᵐ z ∂(P.restrict S), ‖X z ^ 2‖ ≤ 1 := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := hb z
    nlinarith [abs_nonneg (X z), sq_abs (X z)]
  have h := norm_integral_le_of_norm_le_const hsq
  have hr : (P.restrict S).real univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h2 : ‖∫ z in S, X z ^ 2 ∂P‖ ≤ 1 := h.trans (by nlinarith)
  rw [Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

lemma measurable_centeredSelf (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => centeredSelf D q z) := by
  unfold centeredSelf selfOverlap
  exact (QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q).sub measurable_const

lemma abs_centeredSelf_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have h1 := QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h2 := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  unfold centeredSelf selfOverlap expectedSelfOverlap
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma windowMean_close (D : Trial) (η : Measure Level) [IsFiniteMeasure η]
    (hE : Measurable (expectedSelfOverlap D))
    (hE01 : ∀ q, 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1)
    {a b c r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : ∀ᵐ u ∂(volume.restrict (Ioo a b)),
      |expectedSelfOverlap D (restrictedQuantile η u) - c| ≤ r) :
    |windowMean D (windowLaw η a b) - c| ≤ r := by
  have hba : 0 < b - a := by linarith
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hμreal : (volume.restrict (Ioo a b)).real univ = b - a := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal hba.le]
  have hQm := measurable_restrictedQuantile η
  have hfm : AEStronglyMeasurable (fun u => expectedSelfOverlap D (restrictedQuantile η u))
      (volume.restrict (Ioo a b)) :=
    (hE.comp hQm).aestronglyMeasurable
  have hint : Integrable (fun u => expectedSelfOverlap D (restrictedQuantile η u))
      (volume.restrict (Ioo a b)) :=
    (integrable_const (1:ℝ)).mono' hfm (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hE01 (restrictedQuantile η u)).1,
        (hE01 (restrictedQuantile η u)).2])
  have hmean : windowMean D (windowLaw η a b) =
      (b - a)⁻¹ * ∫ u, expectedSelfOverlap D (restrictedQuantile η u)
        ∂(volume.restrict (Ioo a b)) := by
    unfold windowMean windowLaw rankSlice
    rw [integral_smul_measure, integral_map hQm.aemeasurable hE.aestronglyMeasurable,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, smul_eq_mul]
  have hc' : ∀ᵐ u ∂(volume.restrict (Ioo a b)),
      ‖expectedSelfOverlap D (restrictedQuantile η u) - c‖ ≤ r :=
    hc.mono fun u hu => by rwa [Real.norm_eq_abs]
  have hdiff : ∫ u, (expectedSelfOverlap D (restrictedQuantile η u) - c)
      ∂(volume.restrict (Ioo a b)) =
      (∫ u, expectedSelfOverlap D (restrictedQuantile η u) ∂(volume.restrict (Ioo a b))) -
        c * (b - a) := by
    rw [integral_sub hint (integrable_const c), integral_const, smul_eq_mul, hμreal]
    ring
  have hbound := norm_integral_le_of_norm_le_const hc'
  rw [hμreal, Real.norm_eq_abs] at hbound
  rw [hmean]
  have key : (b - a)⁻¹ * (∫ u, expectedSelfOverlap D (restrictedQuantile η u)
      ∂(volume.restrict (Ioo a b))) - c =
      (b - a)⁻¹ * ∫ u, (expectedSelfOverlap D (restrictedQuantile η u) - c)
        ∂(volume.restrict (Ioo a b)) := by
    rw [hdiff]
    field_simp
  rw [key, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  calc (b - a)⁻¹ * |∫ u, (expectedSelfOverlap D (restrictedQuantile η u) - c)
        ∂(volume.restrict (Ioo a b))|
      ≤ (b - a)⁻¹ * (r * (b - a)) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hba.le)
    _ = r := by field_simp

lemma upper_point (hW : RestrictedWindowsStatement) (D : Trial) (hMom : MomentTrial D)
    (j : ℕ) (y : ℝ) (hy : 0 < y) (J : Set ℝ)
    (hJdiam : ∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4)
    (η : Measure Level) [IsFiniteMeasure η]
    (hle : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (m : ℝ) (hm : m = η.real univ)
    (hEmeas : Measurable (expectedSelfOverlap D))
    (hE01 : ∀ q, 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1)
    (hJae : ∀ᵐ u ∂(volume.restrict (Ioo 0 m)),
      expectedSelfOverlap D (restrictedQuantile η u) ∈ J)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < m)
    (hJu : expectedSelfOverlap D (restrictedQuantile η u) ∈ J) :
    ∫ z in {z | y < centeredSelf D (restrictedQuantile η u) z},
        centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D ≤
      64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (m - u)) := by
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  obtain ⟨_, _, _, _, _, _, hfun⟩ := hW D j η hMom hle u m hu0.le hu1 hm.le
  have hgood := hfun u hu0 (hu1.trans_le hm.le)
  dsimp only at hgood
  obtain ⟨hS, hSnorm, hup, _⟩ := hgood
  have hcomp := hup le_rfl
  have hdbound : |windowMean D (windowLaw η u m) -
      expectedSelfOverlap D (restrictedQuantile η u)| ≤ y / 4 := by
    apply windowMean_close D η hEmeas hE01 hu0.le hu1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hu0.le le_rfl) hJae]
      with u' hu'
    exact hJdiam _ hu' _ hJu
  have hd := abs_le.mp hdbound
  have hXL : MemLp (fun z => centeredSelf D (restrictedQuantile η u) z) 2 (physicalLaw D) :=
    MemLp.of_bound (measurable_centeredSelf D _).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact abs_centeredSelf_le D _ z)
  have hb := upper_set_bound (physicalLaw D) (fun z => centeredSelf D (restrictedQuantile η u) z)
    (projectedWindowScore D (restrictedQuantile η u) (windowLaw η u m))
    (measurable_centeredSelf D _) hXL hS
    (windowMean D (windowLaw η u m) - expectedSelfOverlap D (restrictedQuantile η u)) y hy
    (by linarith [hd.2]) hcomp
  calc ∫ z in {z | y < centeredSelf D (restrictedQuantile η u) z},
        centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D
      ≤ 4 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η u m) z) ^ 2 ∂physicalLaw D := hb
    _ ≤ 4 * (16 / (clockMass D.N D.β D.ρ * bandValue D.s j * (m - u))) :=
        mul_le_mul_of_nonneg_left hSnorm (by norm_num)
    _ = 64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (m - u)) := by ring

lemma lower_point (hW : RestrictedWindowsStatement) (D : Trial) (hMom : MomentTrial D)
    (j : ℕ) (y : ℝ) (hy : 0 < y) (J : Set ℝ)
    (hJdiam : ∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4)
    (η : Measure Level) [IsFiniteMeasure η]
    (hle : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (m : ℝ) (hm : m = η.real univ)
    (hEmeas : Measurable (expectedSelfOverlap D))
    (hE01 : ∀ q, 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1)
    (hJae : ∀ᵐ u ∂(volume.restrict (Ioo 0 m)),
      expectedSelfOverlap D (restrictedQuantile η u) ∈ J)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < m)
    (hJu : expectedSelfOverlap D (restrictedQuantile η u) ∈ J) :
    ∫ z in {z | centeredSelf D (restrictedQuantile η u) z < -y},
        centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D ≤
      64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (u - 0)) := by
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  obtain ⟨_, _, _, _, _, _, hfun⟩ := hW D j η hMom hle 0 u le_rfl hu0 (hu1.le.trans hm.le)
  have hgood := hfun u hu0 (hu1.trans_le hm.le)
  dsimp only at hgood
  obtain ⟨hS, hSnorm, _, hlow⟩ := hgood
  have hcomp := hlow le_rfl
  have hdbound : |windowMean D (windowLaw η 0 u) -
      expectedSelfOverlap D (restrictedQuantile η u)| ≤ y / 4 := by
    apply windowMean_close D η hEmeas hE01 le_rfl hu0
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hu1.le) hJae]
      with u' hu'
    exact hJdiam _ hu' _ hJu
  have hd := abs_le.mp hdbound
  have hXL : MemLp (fun z => centeredSelf D (restrictedQuantile η u) z) 2 (physicalLaw D) :=
    MemLp.of_bound (measurable_centeredSelf D _).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact abs_centeredSelf_le D _ z)
  have hb := lower_set_bound (physicalLaw D) (fun z => centeredSelf D (restrictedQuantile η u) z)
    (projectedWindowScore D (restrictedQuantile η u) (windowLaw η 0 u))
    (measurable_centeredSelf D _) hXL hS
    (windowMean D (windowLaw η 0 u) - expectedSelfOverlap D (restrictedQuantile η u)) y hy
    (by linarith [hd.1]) hcomp
  calc ∫ z in {z | centeredSelf D (restrictedQuantile η u) z < -y},
        centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D
      ≤ 4 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η 0 u) z) ^ 2 ∂physicalLaw D := hb
    _ ≤ 4 * (16 / (clockMass D.N D.β D.ρ * bandValue D.s j * (u - 0))) :=
        mul_le_mul_of_nonneg_left hSnorm (by norm_num)
    _ = 64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (u - 0)) := by ring

lemma side_bound (hW : RestrictedWindowsStatement) (D : Trial) (hMom : MomentTrial D)
    (j : ℕ) (y : ℝ) (hy : 0 < y) (J : Set ℝ) (hJmeas : MeasurableSet J)
    (hJdiam : ∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4) (side : Bool)
    (η : Measure Level)
    (hηdef : η = (freeMeasure D).restrict (cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J)) :
    ∫ q, (∫ z in {z | y < (if side then (1:ℝ) else -1) * centeredSelf D q z},
        centeredSelf D q z ^ 2 ∂physicalLaw D) ∂η ≤
      64 * (1 + 2 * |Real.log D.β|) * logSize D.N /
        (clockMass D.N D.β D.ρ * bandValue D.s j) := by
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hN : (0:ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hβpos : 0 < D.β := D.positiveBeta
  have hρ0 : 0 < D.ρ := hMom.2.2.1
  have hρ1 : D.ρ ≤ 1 := D.timeRange.2
  have hs0 : 0 < D.s := D.floorRange.1
  have hs1 : D.s ≤ 1 / 2 := D.floorRange.2
  have hM : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos hN (mul_pos (pow_pos hβpos 2) hρ0)
  have hv0 : 0 < bandValue D.s j := by
    unfold bandValue
    exact mul_pos (pow_pos two_pos j) hs0
  have hL1 : 1 ≤ logSize D.N := by
    unfold logSize
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + D.N by linarith)
    linarith
  have hRHS : 0 ≤ 64 * (1 + 2 * |Real.log D.β|) * logSize D.N /
      (clockMass D.N D.β D.ρ * bandValue D.s j) := by
    apply div_nonneg _ (mul_pos hM hv0).le
    have := abs_nonneg (Real.log D.β)
    have := hL1
    positivity
  by_cases hv : bandValue D.s j ≤ 1
  swap
  · have hempty : cdfBand D j = ∅ := by
      ext q
      constructor
      · intro h
        exact absurd h.1 hv
      · intro h
        simp at h
    have hη0 : η = 0 := by
      rw [hηdef, hempty, Set.empty_inter, Measure.restrict_empty]
    rw [hη0, integral_zero_measure]
    exact hRHS
  by_cases hη0 : η = 0
  · rw [hη0, integral_zero_measure]
    exact hRHS
  haveI : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  haveI : IsFiniteMeasure η := by
    rw [hηdef]
    infer_instance
  obtain ⟨m, hm⟩ : ∃ m, m = η.real univ := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm, measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    exact hη0 (Measure.measure_univ_eq_zero.mp h)
  have hm1 : m ≤ 1 := by
    have hfree : freeMeasure D univ = ENNReal.ofReal (1 - D.s) :=
      QuantitativeFollowup.parisiFreeMeasure_univ _ _
    have hηuniv : η univ ≤ ENNReal.ofReal (1 - D.s) := by
      rw [hηdef, Measure.restrict_apply_univ, ← hfree]
      exact measure_mono (Set.subset_univ _)
    rw [hm, measureReal_def]
    calc (η univ).toReal ≤ (ENNReal.ofReal (1 - D.s)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hηuniv
      _ = 1 - D.s := ENNReal.toReal_ofReal (by linarith)
      _ ≤ 1 := by linarith
  have hmap : (volume.restrict (Ioo 0 m)).map (restrictedQuantile η) = η :=
    map_restrict_eq η m hm
  have hEmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone (n := D.N) D.profile.val D.β (oldTime D)
      D.s hβpos.ne' (by unfold oldTime; linarith)
  have hEmeas : Measurable (expectedSelfOverlap D) := hEmono.measurable
  have hE01 : ∀ q, 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 := fun q =>
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  have hle : η ≤ (freeMeasure D).restrict (cdfBand D j) := by
    rw [hηdef]
    exact Measure.restrict_mono Set.inter_subset_left le_rfl
  have hη_ae : ∀ᵐ q ∂η, expectedSelfOverlap D q ∈ J := by
    rw [ae_iff]
    have hmeas : MeasurableSet {q : Level | ¬ (expectedSelfOverlap D q ∈ J)} :=
      (hEmeas hJmeas).compl
    rw [hηdef, Measure.restrict_apply hmeas]
    have hdisj : {q : Level | ¬ (expectedSelfOverlap D q ∈ J)} ∩
        (cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J) = ∅ := by
      ext q
      constructor
      · rintro ⟨h1, _, h2⟩
        exact absurd h2 h1
      · intro h
        simp at h
    rw [hdisj, measure_empty]
  have hJae := (ae_quantile_iff η hmap (fun q => expectedSelfOverlap D q ∈ J)
    (hEmeas hJmeas)).mp hη_ae
  obtain ⟨K, hKdef⟩ : ∃ K, K = 64 / (clockMass D.N D.β D.ρ * bandValue D.s j) := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hKdef]
    exact div_pos (by norm_num) (mul_pos hM hv0)
  have hB : 0 ≤ K * (1 + max 0 (Real.log (m / K))) :=
    mul_nonneg hKpos.le (by linarith [le_max_left (0:ℝ) (Real.log (m / K))])

  have hmK : m / K ≤ (2 + (D.N:ℝ)) * D.β ^ 2 := by
    have hMvpos : 0 < clockMass D.N D.β D.ρ * bandValue D.s j := mul_pos hM hv0
    have hMv : clockMass D.N D.β D.ρ * bandValue D.s j ≤ D.N * D.β ^ 2 := by
      unfold clockMass fieldSpeed
      have hρv : D.β ^ 2 * D.ρ * bandValue D.s j ≤ D.β ^ 2 := by
        have hb2 : 0 ≤ D.β ^ 2 := sq_nonneg _
        have hρv1 : D.ρ * bandValue D.s j ≤ 1 := by nlinarith
        have : D.β ^ 2 * (D.ρ * bandValue D.s j) ≤ D.β ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hρv1 hb2
        nlinarith
      calc (D.N:ℝ) * (D.β ^ 2 * D.ρ) * bandValue D.s j
          = D.N * (D.β ^ 2 * D.ρ * bandValue D.s j) := by ring
        _ ≤ D.N * D.β ^ 2 := mul_le_mul_of_nonneg_left hρv hN.le
    have hmM : m * (clockMass D.N D.β D.ρ * bandValue D.s j) ≤ D.N * D.β ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hMvpos.le]
    rw [hKdef, div_div_eq_mul_div]
    have hβ2 : 0 ≤ D.β ^ 2 := sq_nonneg _
    have hN2 : (D.N:ℝ) ≤ (2 + (D.N:ℝ)) * 64 := by linarith
    have : m * (clockMass D.N D.β D.ρ * bandValue D.s j) / 64 ≤ (2 + (D.N:ℝ)) * D.β ^ 2 := by
      have h1 : m * (clockMass D.N D.β D.ρ * bandValue D.s j) / 64 ≤ D.N * D.β ^ 2 / 64 :=
        div_le_div_of_nonneg_right hmM (by norm_num)
      have h2 : D.N * D.β ^ 2 / 64 ≤ (2 + (D.N:ℝ)) * D.β ^ 2 := by
        have : (D.N:ℝ) * D.β ^ 2 ≤ (2 + (D.N:ℝ)) * 64 * D.β ^ 2 :=
          mul_le_mul_of_nonneg_right hN2 hβ2
        nlinarith
      linarith
    exact this
  have hlog : max 0 (Real.log (m / K)) ≤ Real.log (2 + D.N) + 2 * |Real.log D.β| := by
    apply max_le
    · have h1 : 0 ≤ Real.log (2 + D.N) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ |Real.log D.β| := abs_nonneg _
      linarith
    · have hpos : 0 < m / K := div_pos hmpos hKpos
      have hlogb : Real.log ((2 + (D.N:ℝ)) * D.β ^ 2) =
          Real.log (2 + D.N) + 2 * Real.log D.β := by
        rw [Real.log_mul (by linarith : (0:ℝ) < 2 + D.N).ne' (pow_pos hβpos 2).ne',
          Real.log_pow]
        push_cast
        ring
      have hle' := Real.log_le_log hpos hmK
      have hb := le_abs_self (Real.log D.β)
      linarith
  have hX : 1 + max 0 (Real.log (m / K)) ≤ (1 + 2 * |Real.log D.β|) * logSize D.N := by
    have h2 : 0 ≤ |Real.log D.β| := abs_nonneg _
    have h3 : 0 ≤ Real.log (2 + D.N) := Real.log_nonneg (by linarith)
    have hLdef : logSize D.N = 1 + Real.log (2 + D.N) := rfl
    rw [hLdef]
    nlinarith [mul_nonneg h2 h3]
  have hfin : K * (1 + max 0 (Real.log (m / K))) ≤
      64 * (1 + 2 * |Real.log D.β|) * logSize D.N /
        (clockMass D.N D.β D.ρ * bandValue D.s j) := by
    calc K * (1 + max 0 (Real.log (m / K)))
        ≤ K * ((1 + 2 * |Real.log D.β|) * logSize D.N) :=
          mul_le_mul_of_nonneg_left hX hKpos.le
      _ = 64 * (1 + 2 * |Real.log D.β|) * logSize D.N /
          (clockMass D.N D.β D.ρ * bandValue D.s j) := by
          rw [hKdef]
          ring
  have key : ∫ q, (∫ z in {z | y < (if side then (1:ℝ) else -1) * centeredSelf D q z},
      centeredSelf D q z ^ 2 ∂physicalLaw D) ∂η ≤ K * (1 + max 0 (Real.log (m / K))) := by
    cases side
    · refine integral_le_of_pointwise η hmap (fun u => min 1 (K / u)) ?_ _ hB
        (integral_min_Ioo hKpos hmpos) _ ?_
      · exact integrable_of_bounded_Ioo (measurable_const.min (measurable_const.div measurable_id))
          m (fun u hu => ⟨le_min zero_le_one (div_nonneg hKpos.le hu.1.le), min_le_left _ _⟩)
      · filter_upwards [hJae, ae_restrict_mem measurableSet_Ioo] with u hJu hu
        have hlow := lower_point hW D hMom j y hy J hJdiam η hle m hm hEmeas hE01 hJae u
          hu.1 hu.2 hJu
        have hset : {z | y < (if false = true then (1:ℝ) else -1) *
            centeredSelf D (restrictedQuantile η u) z} =
            {z | centeredSelf D (restrictedQuantile η u) z < -y} := by
          ext z
          simp only [mem_setOf_eq, Bool.false_eq_true, if_false]
          constructor <;> intro h <;> linarith
        show ∫ z in {z | y < (if false = true then (1:ℝ) else -1) *
            centeredSelf D (restrictedQuantile η u) z},
            centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D ≤ min 1 (K / u)
        rw [hset]
        apply le_min
        · exact setIntegral_sq_le_one (physicalLaw D)
            (fun z => centeredSelf D (restrictedQuantile η u) z)
            (abs_centeredSelf_le D (restrictedQuantile η u)) _
        · calc _ ≤ 64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (u - 0)) := hlow
            _ = K / u := by rw [hKdef, sub_zero, div_div]
    · have hrefl := integral_Ioo_reflect (fun t => min 1 (K / t)) hmpos.le
      refine integral_le_of_pointwise η hmap (fun u => min 1 (K / (m - u))) ?_ _ hB ?_ _ ?_
      · exact integrable_of_bounded_Ioo
          (measurable_const.min (measurable_const.div (measurable_const.sub measurable_id)))
          m (fun u hu => ⟨le_min zero_le_one (div_nonneg hKpos.le (sub_pos.mpr hu.2).le),
            min_le_left _ _⟩)
      · show ∫ u in Ioo 0 m, min 1 (K / (m - u)) ≤ _
        rw [hrefl]
        exact integral_min_Ioo hKpos hmpos
      · filter_upwards [hJae, ae_restrict_mem measurableSet_Ioo] with u hJu hu
        have hup := upper_point hW D hMom j y hy J hJdiam η hle m hm hEmeas hE01 hJae u
          hu.1 hu.2 hJu
        have hset : {z | y < (if true = true then (1:ℝ) else -1) *
            centeredSelf D (restrictedQuantile η u) z} =
            {z | y < centeredSelf D (restrictedQuantile η u) z} := by
          ext z
          simp only [mem_setOf_eq, if_true, one_mul]
        show ∫ z in {z | y < (if true = true then (1:ℝ) else -1) *
            centeredSelf D (restrictedQuantile η u) z},
            centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D ≤ min 1 (K / (m - u))
        rw [hset]
        apply le_min
        · exact setIntegral_sq_le_one (physicalLaw D)
            (fun z => centeredSelf D (restrictedQuantile η u) z)
            (abs_centeredSelf_le D (restrictedQuantile η u)) _
        · calc _ ≤ 64 / (clockMass D.N D.β D.ρ * bandValue D.s j * (m - u)) := hup
            _ = K / (m - u) := by rw [hKdef, div_div]
  exact key.trans hfin

end MeanBinTailsDeps

end SKUpper

public theorem SKUpper.meanBinTails_of_deps :
    SKUpper.RestrictedWindowsStatement → SKUpper.MeanBinTailsOfDepsStatement := by
  unfold SKUpper.MeanBinTailsOfDepsStatement SKUpper.MeanBinTailsStatement
  intro hW _ β hβ
  refine ⟨64 * (1 + 2 * |Real.log β|), by positivity, ?_⟩
  intro D hDβ hMom j y hy _hy2 J hJmeas _hJconn hJdiam side
  intro η
  have hL := SKUpper.MeanBinTailsDeps.side_bound hW D hMom j y hy J hJmeas hJdiam side η rfl
  subst hDβ
  have hMpos : 0 < SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s j := by
    have hN : (0:ℝ) < D.N := by exact_mod_cast D.positiveSize
    have hρ0 : 0 < D.ρ := hMom.2.2.1
    have hs0 : 0 < D.s := D.floorRange.1
    have hbpos : 0 < D.β := D.positiveBeta
    unfold SKUpper.clockMass SKUpper.fieldSpeed SKUpper.bandValue
    exact mul_pos (mul_pos hN (mul_pos (pow_pos hbpos 2) hρ0)) (mul_pos (pow_pos two_pos j) hs0)
  have hL1 : (1:ℝ) ≤ SKUpper.logSize D.N := by
    unfold SKUpper.logSize
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + D.N by
      have : (0:ℝ) ≤ D.N := Nat.cast_nonneg _
      linarith)
    linarith
  have hC1 : (1:ℝ) ≤ 64 * (1 + 2 * |Real.log D.β|) := by
    have := abs_nonneg (Real.log D.β)
    linarith
  have hLC : SKUpper.logSize D.N ≤ SKUpper.logSize D.N ^ (64 * (1 + 2 * |Real.log D.β|)) := by
    calc SKUpper.logSize D.N = SKUpper.logSize D.N ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ SKUpper.logSize D.N ^ (64 * (1 + 2 * |Real.log D.β|)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hC1
  have hstep : 64 * (1 + 2 * |Real.log D.β|) * SKUpper.logSize D.N /
      (SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s j) ≤
      64 * (1 + 2 * |Real.log D.β|) * SKUpper.logSize D.N ^ (64 * (1 + 2 * |Real.log D.β|)) /
      (SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s j) := by
    apply div_le_div_of_nonneg_right _ hMpos.le
    exact mul_le_mul_of_nonneg_left hLC (by positivity)
  exact hL.trans hstep
