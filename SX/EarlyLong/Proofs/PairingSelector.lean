module
public import SX.EarlyLong.Statements.Pairing

namespace SKSharp.EarlyLong.Proofs
open MeasureTheory Set Filter Topology SKUpper

private noncomputable def qL (n : ℕ) : Level :=
  Set.projIcc (0:ℝ) 1 zero_le_one (((Nat.unpair n).2 : ℝ) / (2:ℝ) ^ (Nat.unpair n).1)

private lemma qL_pair_val (j k : ℕ) (h : (k:ℝ) / (2:ℝ) ^ j ∈ Icc (0:ℝ) 1) :
    (qL (Nat.pair j k)).1 = (k:ℝ) / (2:ℝ) ^ j := by
  unfold qL
  rw [Nat.unpair_pair]
  dsimp only
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

private noncomputable def Hf (G : Level → Level → ℝ) (ν : Measure Level) (w : Level × Level) : ℝ :=
  ∫ z in Icc w.2 1, G w.1 z ∂ν

private noncomputable def Kf (G : Level → Level → ℝ) : (Level × Level) × Level → ℝ :=
  {x : (Level × Level) × Level | x.2 ∈ Icc x.1.2 1}.indicator (fun x => G x.1.1 x.2)

private lemma Hf_eq (G : Level → Level → ℝ) (ν : Measure Level) (w : Level × Level) :
    Hf G ν w = ∫ z, Kf G (w, z) ∂ν := by
  unfold Hf Kf
  rw [← integral_indicator measurableSet_Icc]
  rfl

private lemma Kf_measurable {G : Level → Level → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable (Kf G) := by
  have h1 : Measurable (fun x : (Level × Level) × Level => G x.1.1 x.2) :=
    hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet {x : (Level × Level) × Level | x.2 ∈ Icc x.1.2 1} := by
    have e : {x : (Level × Level) × Level | x.2 ∈ Icc x.1.2 1} =
        {x : (Level × Level) × Level | x.1.2 ≤ x.2} ∩ {x : (Level × Level) × Level | x.2 ≤ 1} := by
      ext x
      exact Iff.rfl
    rw [e]
    exact (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  exact h1.indicator hS

private lemma Hf_measurable {G : Level → Level → ℝ} {ν : Measure Level} [IsFiniteMeasure ν]
    (hG : Measurable (Function.uncurry G)) : Measurable (Hf G ν) := by
  have hK := (Kf_measurable hG).stronglyMeasurable
  have hs := hK.integral_prod_right' (ν := ν)
  have e : Hf G ν = fun w => ∫ z, Kf G (w, z) ∂ν := funext (Hf_eq G ν)
  rw [e]
  exact hs.measurable

private noncomputable def sel (G : Level → Level → ℝ) (ν : Measure Level) : ℕ → Level → Level
  | 0 => fun _ => qL 0
  | n + 1 => fun p =>
    if |Hf G ν (p, qL (n + 1))| ≤ |Hf G ν (p, sel G ν n p)| then sel G ν n p else qL (n + 1)

private lemma sel_measurable {G : Level → Level → ℝ} {ν : Measure Level} [IsFiniteMeasure ν]
    (hG : Measurable (Function.uncurry G)) : ∀ n, Measurable (sel G ν n) := by
  have hH := Hf_measurable (ν := ν) hG
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable (fun p => if |Hf G ν (p, qL (n + 1))| ≤ |Hf G ν (p, sel G ν n p)|
      then sel G ν n p else qL (n + 1))
    have h1 : Measurable (fun p : Level => |Hf G ν (p, qL (n + 1))|) :=
      continuous_abs.measurable.comp (hH.comp (measurable_id.prodMk measurable_const))
    have h2 : Measurable (fun p : Level => |Hf G ν (p, sel G ν n p)|) :=
      continuous_abs.measurable.comp (hH.comp (measurable_id.prodMk ih))
    exact Measurable.ite (measurableSet_le h1 h2) ih measurable_const

private lemma sel_mono (G : Level → Level → ℝ) (ν : Measure Level) (n : ℕ) (p : Level) :
    |Hf G ν (p, sel G ν n p)| ≤ |Hf G ν (p, sel G ν (n + 1) p)| := by
  simp only [sel]
  split_ifs with h
  · exact le_rfl
  · exact (not_le.mp h).le

private lemma sel_bound (G : Level → Level → ℝ) (ν : Measure Level) (n i : ℕ) (hi : i ≤ n)
    (p : Level) : |Hf G ν (p, qL i)| ≤ |Hf G ν (p, sel G ν n p)| := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [sel]
  | succ n ih =>
    by_cases hin : i ≤ n
    · exact (ih i hin).trans (sel_mono G ν n p)
    · have hi' : i = n + 1 := by omega
      subst hi'
      simp only [sel]
      split_ifs with h2
      · exact h2
      · exact le_rfl

private noncomputable def kk (y : ℝ) (j : ℕ) : ℕ := ⌊y * 2 ^ j⌋₊

private noncomputable def aa (y : ℝ) (j : ℕ) : ℝ := (kk y j : ℝ) / 2 ^ j

private lemma aa_le {y : ℝ} (hy0 : 0 ≤ y) (j : ℕ) : aa y j ≤ y := by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  unfold aa kk
  rw [div_le_iff₀ h2]
  exact Nat.floor_le (mul_nonneg hy0 h2.le)

private lemma aa_gt (y : ℝ) (j : ℕ) : y - ((2:ℝ) ^ j)⁻¹ < aa y j := by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  unfold aa kk
  rw [lt_div_iff₀ h2, sub_mul, inv_mul_cancel₀ h2.ne']
  have := Nat.lt_floor_add_one (y * 2 ^ j)
  linarith

private lemma aa_mem {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (j : ℕ) : aa y j ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, (aa_le hy0 j).trans hy1⟩
  unfold aa
  positivity

private lemma approx_tendsto (G : Level → Level → ℝ) (ν : Measure Level) [IsFiniteMeasure ν]
    (p : Level) (hm : Measurable (G p)) (hi : Integrable (G p) ν) (y : Level) :
    Tendsto (fun j : ℕ => Hf G ν (p, qL (Nat.pair j (kk (y:ℝ) j)))) atTop
      (𝓝 (Hf G ν (p, y))) := by
  have hy : (y:ℝ) ∈ Icc (0:ℝ) 1 := y.2
  have hy0 : (0:ℝ) ≤ y := hy.1
  have hy1 : (y:ℝ) ≤ 1 := hy.2
  have hqv : ∀ j, (qL (Nat.pair j (kk (y:ℝ) j))).1 = aa (y:ℝ) j :=
    fun j => qL_pair_val j (kk (y:ℝ) j) (aa_mem hy0 hy1 j)
  have ha_tend : Tendsto (fun j => aa (y:ℝ) j) atTop (𝓝 (y:ℝ)) := by
    have hinv : Tendsto (fun j : ℕ => ((2:ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hlow : Tendsto (fun j : ℕ => (y:ℝ) - ((2:ℝ) ^ j)⁻¹) atTop (𝓝 (y:ℝ)) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (y:ℝ)) atTop (𝓝 (y:ℝ))).sub hinv
      rwa [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun j => (aa_gt (y:ℝ) j).le) (fun j => aa_le hy0 j)
  have hind : ∀ x : Level, Hf G ν (p, x) = ∫ z, (Icc x 1).indicator (G p) z ∂ν :=
    fun x => (integral_indicator measurableSet_Icc).symm
  simp only [hind]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G p z‖) ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun j => (hm.indicator measurableSet_Icc).aestronglyMeasurable
  · exact Eventually.of_forall fun j => Eventually.of_forall fun z =>
      norm_indicator_le_norm_self (G p) z
  · refine ae_of_all _ fun z => ?_
    have hz1 : z ≤ (1 : Level) := Subtype.coe_le_coe.mp z.2.2
    by_cases hz : y ≤ z
    · have hmem : ∀ j, z ∈ Icc (qL (Nat.pair j (kk (y:ℝ) j))) 1 := by
        intro j
        refine ⟨?_, hz1⟩
        apply Subtype.coe_le_coe.mp
        rw [hqv j]
        exact (aa_le hy0 j).trans (Subtype.coe_le_coe.mpr hz)
      have hzI : z ∈ Icc y 1 := ⟨hz, hz1⟩
      rw [indicator_of_mem hzI]
      exact tendsto_const_nhds.congr (fun j => (indicator_of_mem (hmem j) (G p)).symm)
    · have hz' : z < y := not_le.mp hz
      have hzR : (z:ℝ) < (y:ℝ) := Subtype.coe_lt_coe.mpr hz'
      have hev : ∀ᶠ j in atTop, (z:ℝ) < aa (y:ℝ) j := (tendsto_order.1 ha_tend).1 _ hzR
      have hnI : z ∉ Icc y 1 := fun h => (not_le.mpr hz') h.1
      rw [indicator_of_notMem hnI]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with j hj
      have hnot : z ∉ Icc (qL (Nat.pair j (kk (y:ℝ) j))) 1 := fun h => by
        have h' : (qL (Nat.pair j (kk (y:ℝ) j))).1 ≤ (z:ℝ) := Subtype.coe_le_coe.mpr h.1
        rw [hqv j] at h'
        exact absurd h' (not_le.mpr hj)
      exact (indicator_of_notMem hnot _).symm

public theorem PairingSelector : SKSharp.EL.PairingSelectorStatement := by
  unfold SKSharp.EL.PairingSelectorStatement
  intro η ν _ _ G d hT
  unfold SKSharp.EL.TailPrice at hT
  obtain ⟨hG, hGi, hL⟩ := hT
  have hPaid : ∀ n, Integrable (fun p => Hf G ν (p, sel G ν n p)) η ∧
      ∫ p, |Hf G ν (p, sel G ν n p)| ∂η ≤ d :=
    fun n => hL _ (sel_measurable hG n)
  have hd0 : 0 ≤ d := le_trans (integral_nonneg fun p => abs_nonneg _) (hPaid 0).2
  have hMeas : ∀ n, Measurable (fun p => ENNReal.ofReal |Hf G ν (p, sel G ν n p)|) := fun n =>
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable).comp
      ((Hf_measurable hG).comp (measurable_id.prodMk (sel_measurable hG n))))
  have hmono : Monotone (fun n p => ENNReal.ofReal |Hf G ν (p, sel G ν n p)|) := by
    refine monotone_nat_of_le_succ ?_
    intro n p
    exact ENNReal.ofReal_le_ofReal (sel_mono G ν n p)
  obtain ⟨N, hN⟩ : ∃ N : Level → ENNReal,
      N = fun p => ⨆ n, ENNReal.ofReal |Hf G ν (p, sel G ν n p)| := ⟨_, rfl⟩
  have hNle : ∀ n p, ENNReal.ofReal |Hf G ν (p, sel G ν n p)| ≤ N p := fun n p => by
    rw [hN]
    exact le_iSup (fun n => ENNReal.ofReal |Hf G ν (p, sel G ν n p)|) n
  have hNm : Measurable N := by
    rw [hN]
    exact Measurable.iSup hMeas
  have hlint : ∫⁻ p, N p ∂η ≤ ENNReal.ofReal d := by
    have e : ∫⁻ p, N p ∂η = ⨆ n, ∫⁻ p, ENNReal.ofReal |Hf G ν (p, sel G ν n p)| ∂η := by
      rw [hN]
      exact lintegral_iSup hMeas hmono
    rw [e]
    refine iSup_le fun n => ?_
    have h1 := (hPaid n).1.abs
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun p => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hPaid n).2
  have hNfin : ∫⁻ p, N p ∂η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
  refine ⟨fun p => (N p).toReal, integrable_toReal_of_lintegral_ne_top hNm.aemeasurable hNfin,
    ?_, ?_⟩
  · rw [integral_toReal hNm.aemeasurable (ae_lt_top hNm hNfin)]
    exact ENNReal.toReal_le_of_le_ofReal hd0 hlint
  · filter_upwards [ae_lt_top hNm hNfin, Integrable.prod_right_ae hGi] with p hNp hGp
    have hGm : Measurable (G p) := hG.comp (measurable_const.prodMk measurable_id)
    have hbound : ∀ i, |Hf G ν (p, qL i)| ≤ (N p).toReal := by
      intro i
      have h1 := sel_bound G ν i i le_rfl p
      exact h1.trans ((ENNReal.ofReal_le_iff_le_toReal hNp.ne).1 (hNle i p))
    intro y
    have hlim := (continuous_abs.tendsto _).comp (approx_tendsto G ν p hGm hGp y)
    exact le_of_tendsto' hlim fun j => hbound _

end SKSharp.EarlyLong.Proofs
