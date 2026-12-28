module
public import SX.Long.Statements.Exterior
public import PlacementCount

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter Topology SKUpper SKSharp.Long.Exterior

private noncomputable def lowMap (k : ℕ) (z : SKSharp.LongList) : Level :=
  projIcc (0:ℝ) 1 zero_le_one ((z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)))

private theorem lowMap_frac (k : ℕ) : (0:ℝ) < 1 / ((k:ℝ) + 1) ∧ 1 / ((k:ℝ) + 1) ≤ 1 := by
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private theorem lowMap_mem (k : ℕ) (z : SKSharp.LongList) (hz : strict z) :
    (z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)) ∈ Icc (0:ℝ) 1 := by
  have hz' : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := hz
  have hlt : (z.2:ℝ) < (z.1:ℝ) := Subtype.coe_lt_coe.mpr hz'.2.1
  have h0 : (0:ℝ) ≤ (z.2:ℝ) := (Set.mem_Icc.mp z.2.2).1
  have h1 : (z.1:ℝ) ≤ 1 := (Set.mem_Icc.mp z.1.2).2
  obtain ⟨hs0, hs1⟩ := lowMap_frac k
  have hd0 : (0:ℝ) ≤ (z.1:ℝ) - (z.2:ℝ) := by linarith
  have hm1 : 0 ≤ ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)) := mul_nonneg hd0 hs0.le
  have hm2 : ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)) ≤ (z.1:ℝ) - (z.2:ℝ) := by
    have := mul_le_mul_of_nonneg_left hs1 hd0
    linarith
  exact ⟨by linarith, by linarith⟩

private theorem lowMap_val (k : ℕ) (z : SKSharp.LongList) (hz : strict z) :
    ((lowMap k z : Level) : ℝ) = (z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)) := by
  unfold lowMap
  rw [projIcc_of_mem zero_le_one (lowMap_mem k z hz)]

private theorem lowMap_bounds (k : ℕ) (z : SKSharp.LongList) (hz : strict z) :
    z.2 < lowMap k z ∧ lowMap k z ≤ z.1 := by
  have hz' : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := hz
  obtain ⟨hs0, hs1⟩ := lowMap_frac k
  have hd : (0:ℝ) < (z.1:ℝ) - (z.2:ℝ) := by
    have := Subtype.coe_lt_coe.mpr hz'.2.1
    linarith
  constructor
  · rw [← Subtype.coe_lt_coe, lowMap_val k z hz]
    nlinarith [mul_pos hd hs0]
  · rw [← Subtype.coe_le_coe, lowMap_val k z hz]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hd.le]

private theorem lowMap_lower (k : ℕ) : Lower (lowMap k) := by
  unfold Lower
  refine ⟨?_, fun z hz => lowMap_bounds k z hz⟩
  have hA : Measurable (fun z : SKSharp.LongList => (z.2:ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hB : Measurable (fun z : SKSharp.LongList => (z.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hreal : Measurable (fun z : SKSharp.LongList =>
      (z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1))) :=
    hA.add ((hB.sub hA).mul measurable_const)
  unfold lowMap
  exact (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).measurable.comp hreal

private theorem lowMap_tendsto (z : SKSharp.LongList) (hz : strict z) :
    Tendsto (fun k : ℕ => (lowMap k z, z.2)) atTop (𝓝 (z.2, z.2)) := by
  refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
  rw [tendsto_subtype_rng]
  have hfun : (fun k : ℕ => ((lowMap k z : Level) : ℝ)) =
      fun k : ℕ => (z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)) :=
    funext fun k => lowMap_val k z hz
  rw [hfun]
  have h : Tendsto (fun k : ℕ => (z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * (1 / ((k:ℝ) + 1)))
      atTop (𝓝 ((z.2:ℝ) + ((z.1:ℝ) - (z.2:ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at h
  exact h

private theorem rise_tendsto (G : SKSharp.LongList → ℝ)
    (hcont : ContinuousOn G {z : SKSharp.LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1})
    (z : SKSharp.LongList) (hz : strict z) :
    Tendsto (fun k : ℕ => rise (lowMap k) G z) atTop (𝓝 (-(SKSharp.Long.diff G z))) := by
  have hz' : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := hz
  have hmem : (z.2, z.2) ∈ {z : SKSharp.LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} :=
    show 0 < z.2 ∧ z.2 ≤ z.2 ∧ z.2 < 1 from ⟨hz'.1, le_refl _, lt_trans hz'.2.1 hz'.2.2⟩
  have hev : ∀ᶠ k : ℕ in atTop, (lowMap k z, z.2) ∈
      {z : SKSharp.LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} := by
    refine Eventually.of_forall fun k => ?_
    obtain ⟨hl1, hl2⟩ := lowMap_bounds k z hz
    show 0 < z.2 ∧ z.2 ≤ lowMap k z ∧ lowMap k z < 1
    exact ⟨hz'.1, hl1.le, lt_of_le_of_lt hl2 hz'.2.2⟩
  have hcw := hcont _ hmem
  have hlim : Tendsto (fun k : ℕ => G (lowMap k z, z.2)) atTop (𝓝 (G (z.2, z.2))) :=
    hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lowMap_tendsto z hz, hev⟩)
  have hfin : Tendsto (fun k : ℕ => G z - G (lowMap k z, z.2)) atTop
      (𝓝 (G z - G (z.2, z.2))) :=
    tendsto_const_nhds.sub hlim
  have heq : -(SKSharp.Long.diff G z) = G z - G (z.2, z.2) := by
    unfold SKSharp.Long.diff SKSharp.Long.diag
    ring
  rw [heq]
  exact hfin

private theorem sum_map_sub_aux {α : Type} (L : List α) (g h : α → ℝ) :
    (L.map g).sum - (L.map h).sum = (L.map fun a => g a - h a).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

private theorem list_sum_integrable_aux {α : Type} [MeasurableSpace α] (μ : Measure α) :
    ∀ L : List (α → ℝ), (∀ g ∈ L, Integrable g μ) →
      Integrable (fun z => (L.map fun g => g z).sum) μ
  | [], _ => by
    simp
  | g :: L, h => by
    have hg := h g (List.mem_cons_self ..)
    have hL : ∀ g' ∈ L, Integrable g' μ := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have hS := list_sum_integrable_aux μ L hL
    have hsum := hg.add hS
    simp only [List.map_cons, List.sum_cons]
    exact hsum

private theorem list_abs_integral_aux {α : Type} [MeasurableSpace α] (μ : Measure α) :
    ∀ L : List (α → ℝ), (∀ g ∈ L, Integrable g μ) →
      ∫ z, |(L.map fun g => g z).sum| ∂μ ≤ (L.map fun g => ∫ z, |g z| ∂μ).sum
  | [], _ => by simp
  | g :: L, h => by
    have hg := h g (List.mem_cons_self ..)
    have hL : ∀ g' ∈ L, Integrable g' μ := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have hS := list_sum_integrable_aux μ L hL
    have ih := list_abs_integral_aux μ L hL
    have hmono : ∫ z, |g z + (L.map fun g => g z).sum| ∂μ
        ≤ ∫ z, (|g z| + |(L.map fun g => g z).sum|) ∂μ :=
      integral_mono (hg.add hS).abs (hg.abs.add hS.abs) fun z => abs_add_le _ _
    have hadd : ∫ z, (|g z| + |(L.map fun g => g z).sum|) ∂μ
        = (∫ z, |g z| ∂μ) + ∫ z, |(L.map fun g => g z).sum| ∂μ :=
      integral_add hg.abs hS.abs
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem tags_marks_len {O : Type} (I : Finset ℕ) :
    (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := O)) I).length = 2 * I.card :=
  SKSharp.Cavity.tags_len (pair := SKSharp.Heat.MarkedNames.marks) (fun _ => rfl) I

private theorem rest_length_aux (f : SKSharp.Long.Exterior.Panel) :
    f.rest.length ≤ 614656 := by
  have hs : f.slots.length = 4 := by
    have h := congrArg List.length f.comb.tags_eq
    rw [List.length_map, tags_marks_len, Finset.card_pair f.ne] at h
    omega
  have hb : f.base.size = 6 := by
    unfold SKSharp.Long.Exterior.Panel.base SKSharp.Long.Exterior.tree
      SKSharp.Heat.Sites.historyTree
    rw [SKSharp.Heat.Placement.comb_size]
    rfl
  have h := SKSharp.Heat.Placement.route_count 0 f.slots f.base
  rw [hs, hb] at h
  have hall : f.all.length ≤ 614656 := by
    have e : f.all = SKSharp.Heat.Placement.routes 0 f.slots f.base := rfl
    rw [e]
    norm_num at h
    exact h
  unfold SKSharp.Long.Exterior.Panel.rest
  exact (List.length_filter_le _ _).trans hall

public theorem ExteriorLimit : SKSharp.Long.Exterior.LimitStatement := by
  unfold SKSharp.Long.Exterior.LimitStatement
  intro d t hd f G hE hrise
  unfold SKSharp.Long.Exterior.Extends at hE
  obtain ⟨hcont, hreg⟩ := hE
  have hcost0 : 0 ≤ cost d := hd.scale.rate.1
  have ht12 : (10:ℝ) ^ 12 ≤ t := hd.scale.large
  have ht0 : 0 ≤ t := by norm_num at ht12; linarith
  have hlen : ((f.rest.length : ℕ) : ℝ) ≤ 614656 := by
    exact_mod_cast rest_length_aux f
  have hNt : ((f.rest.length : ℕ) : ℝ) ≤ t := by
    norm_num at ht12
    linarith
  have hgood : ∀ᵐ z ∂d.π, strict z := hd.support.good.mono fun z hz => hz.1
  have hk : ∀ k : ℕ, Integrable (fun z => rise (lowMap k) G z) d.π ∧
      ∫ z, |rise (lowMap k) G z| ∂d.π ≤ ((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d) := by
    intro k
    have hlow := lowMap_lower k
    have hLint : ∀ g ∈ f.rest.map (fun r => rise (lowMap k) (route d f r)),
        Integrable g d.π := by
      intro g hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      exact (hrise _ hlow r hr).1
    have hid : ∀ z, strict z → rise (lowMap k) G z
        = ((f.rest.map fun r => rise (lowMap k) (route d f r)).map fun g => g z).sum := by
      intro z hz
      have hz' : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := hz
      obtain ⟨hb1, hb2⟩ := lowMap_bounds k z hz
      have hbot : strict (lowMap k z, z.2) :=
        show 0 < z.2 ∧ z.2 < lowMap k z ∧ lowMap k z < 1 from
          ⟨hz'.1, hb1, lt_of_le_of_lt hb2 hz'.2.2⟩
      have key := sum_map_sub_aux f.rest (fun r => route d f r z)
        (fun r => route d f r (lowMap k z, z.2))
      simp only [rise, bottom, List.map_map, Function.comp_def]
      rw [hreg z hz, hreg (lowMap k z, z.2) hbot]
      unfold SKSharp.Long.Exterior.regular
      rw [key]
    have hae : (fun z => rise (lowMap k) G z) =ᵐ[d.π]
        (fun z => ((f.rest.map fun r => rise (lowMap k) (route d f r)).map fun g => g z).sum) := by
      filter_upwards [hgood] with z hz using hid z hz
    have hS := list_sum_integrable_aux d.π _ hLint
    have hIk : Integrable (fun z => rise (lowMap k) G z) d.π := hS.congr hae.symm
    have hbd : ∫ z, |rise (lowMap k) G z| ∂d.π
        ≤ ((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d) := by
      have h1 : ∫ z, |rise (lowMap k) G z| ∂d.π
          = ∫ z, |((f.rest.map fun r => rise (lowMap k) (route d f r)).map fun g => g z).sum| ∂d.π := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with z hz
        simp only [hz]
      rw [h1]
      refine (list_abs_integral_aux d.π _ hLint).trans ?_
      have hle : ∀ x ∈ (f.rest.map fun r => rise (lowMap k) (route d f r)).map
          (fun g => ∫ z, |g z| ∂d.π), x ≤ t ^ 5 * cost d := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
        exact (hrise _ hlow r hr).2
      have hsum := List.sum_le_length_nsmul _ _ hle
      rw [List.length_map, List.length_map, nsmul_eq_mul] at hsum
      exact hsum
    exact ⟨hIk, hbd⟩
  have hkle : ∀ k : ℕ, ∫⁻ z, ENNReal.ofReal |rise (lowMap k) G z| ∂d.π
      ≤ ENNReal.ofReal (((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d)) := by
    intro k
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hk k).2)
    exact (ofReal_integral_eq_lintegral_ofReal (hk k).1.abs
      (Eventually.of_forall fun z => abs_nonneg _)).symm
  have hmeas : ∀ k : ℕ, AEMeasurable (fun z => ENNReal.ofReal |rise (lowMap k) G z|) d.π :=
    fun k => ((hk k).1.abs.aemeasurable).ennreal_ofReal
  have hlimae : ∀ᵐ z ∂d.π, Tendsto (fun k : ℕ => ENNReal.ofReal |rise (lowMap k) G z|) atTop
      (𝓝 (ENNReal.ofReal |SKSharp.Long.diff G z|)) := by
    filter_upwards [hgood] with z hz
    have h1 := (continuous_abs.tendsto (-(SKSharp.Long.diff G z))).comp
      (rise_tendsto G hcont z hz)
    rw [abs_neg] at h1
    exact ENNReal.tendsto_ofReal h1
  have hlin : ∫⁻ z, ENNReal.ofReal |SKSharp.Long.diff G z| ∂d.π
      ≤ ENNReal.ofReal (((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d)) := by
    calc ∫⁻ z, ENNReal.ofReal |SKSharp.Long.diff G z| ∂d.π
        = ∫⁻ z, liminf (fun k : ℕ => ENNReal.ofReal |rise (lowMap k) G z|) atTop ∂d.π := by
          apply lintegral_congr_ae
          filter_upwards [hlimae] with z hz
          exact hz.liminf_eq.symm
      _ ≤ liminf (fun k : ℕ => ∫⁻ z, ENNReal.ofReal |rise (lowMap k) G z| ∂d.π) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal (((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d)) :=
          liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hkle))
  have hdiff_meas : AEMeasurable (fun z => SKSharp.Long.diff G z) d.π := by
    have h := aemeasurable_of_tendsto_metrizable_ae' (μ := d.π)
      (f := fun k z => rise (lowMap k) G z) (g := fun z => -(SKSharp.Long.diff G z))
      (fun k => (hk k).1.aemeasurable) (hgood.mono fun z hz => rise_tendsto G hcont z hz)
    have h2 : AEMeasurable (fun z => -(-(SKSharp.Long.diff G z))) d.π := h.neg
    simpa only [neg_neg] using h2
  have hfin : Integrable (fun z => SKSharp.Long.diff G z) d.π := by
    refine ⟨hdiff_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ z, ENNReal.ofReal ‖SKSharp.Long.diff G z‖ ∂d.π
        = ∫⁻ z, ENNReal.ofReal |SKSharp.Long.diff G z| ∂d.π := by
          simp only [Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d)) := hlin
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  have hBle : ((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d) ≤ t ^ 6 * cost d := by
    have h5 : 0 ≤ t ^ 5 * cost d := mul_nonneg (pow_nonneg ht0 _) hcost0
    calc ((f.rest.length : ℕ) : ℝ) * (t ^ 5 * cost d) ≤ t * (t ^ 5 * cost d) :=
          mul_le_mul_of_nonneg_right hNt h5
      _ = t ^ 6 * cost d := by ring
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => |SKSharp.Long.diff G z|)
    (Eventually.of_forall fun z => abs_nonneg _) hfin.abs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (pow_nonneg ht0 _) hcost0)
    (hlin.trans (ENNReal.ofReal_le_ofReal hBle))

end SKSharp.Long.Proofs
