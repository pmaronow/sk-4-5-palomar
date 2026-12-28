module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set

private theorem rpow_split (u : ℝ) (hu : 0 ≤ u) :
    u ^ (97/32:ℝ) = (u ^ (3:ℝ)) ^ (31/32:ℝ) * (u ^ (4:ℝ)) ^ (1/32:ℝ) := by
  rw [← Real.rpow_mul hu, ← Real.rpow_mul hu,
    ← Real.rpow_add' hu (show (3:ℝ) * (31/32) + 4 * (1/32) ≠ 0 by norm_num)]
  congr 1
  norm_num

private theorem holder_core {T : Type*} [MeasurableSpace T] (χ : Measure T) {a b : T → ℝ}
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t) (ha : Integrable a χ) (hb : Integrable b χ) :
    Integrable (fun t => a t ^ (31/32:ℝ) * b t ^ (1/32:ℝ)) χ ∧
      ∫ t, a t ^ (31/32:ℝ) * b t ^ (1/32:ℝ) ∂χ ≤
        (∫ t, a t ∂χ) ^ (31/32:ℝ) * (∫ t, b t ∂χ) ^ (1/32:ℝ) := by
  have hpq : (32/31:ℝ).HolderConjugate (32:ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hfm : AEStronglyMeasurable (fun t => a t ^ (31/32:ℝ)) χ :=
    (ha.aemeasurable.pow_const _).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun t => b t ^ (1/32:ℝ)) χ :=
    (hb.aemeasurable.pow_const _).aestronglyMeasurable
  have hfpow : ∀ t, (a t ^ (31/32:ℝ)) ^ (32/31:ℝ) = a t := fun t => by
    rw [← Real.rpow_mul (ha0 t)]
    norm_num
  have hgpow : ∀ t, (b t ^ (1/32:ℝ)) ^ (32:ℝ) = b t := fun t => by
    rw [← Real.rpow_mul (hb0 t)]
    norm_num
  have hfL : MemLp (fun t => a t ^ (31/32:ℝ)) (ENNReal.ofReal (32/31)) χ := by
    refine (integrable_norm_rpow_iff hfm (by simp [hpq.pos]) ENNReal.ofReal_ne_top).1 ?_
    have e : (fun t => ‖a t ^ (31/32:ℝ)‖ ^ (ENNReal.ofReal (32/31)).toReal) = a := by
      funext t
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha0 t) _),
        ENNReal.toReal_ofReal hpq.nonneg, hfpow]
    rw [e]
    exact ha
  have hgL : MemLp (fun t => b t ^ (1/32:ℝ)) (ENNReal.ofReal (32:ℝ)) χ := by
    refine (integrable_norm_rpow_iff hgm (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top).1 ?_
    have e : (fun t => ‖b t ^ (1/32:ℝ)‖ ^ (ENNReal.ofReal (32:ℝ)).toReal) = b := by
      funext t
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb0 t) _),
        ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 32), hgpow]
    rw [e]
    exact hb
  have hint : Integrable (fun t => a t ^ (31/32:ℝ) * b t ^ (1/32:ℝ)) χ := by
    refine Integrable.mono' ((ha.const_mul (31/32:ℝ)).add (hb.const_mul (1/32:ℝ)))
      (hfm.mul hgm) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha0 t) _) (Real.rpow_nonneg (hb0 t) _))]
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (ha0 t) (hb0 t) (by norm_num)
  have hHol := integral_mul_le_Lp_mul_Lq_of_nonneg (f := fun t => a t ^ (31/32:ℝ))
    (g := fun t => b t ^ (1/32:ℝ)) hpq
    (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (ha0 t) _)
    (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (hb0 t) _) hfL hgL
  simp only [hfpow, hgpow, one_div_div] at hHol
  exact ⟨hint, hHol⟩

private theorem interp_bound {Z : Type*} [MeasurableSpace Z] (χ : Measure Z) (c a b : Z → ℝ)
    (hc : Integrable c χ) (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t)
    (ha : Integrable a χ) (hb : Integrable b χ)
    (hpt : ∀ t, c t ≤ a t ^ (31/32:ℝ) * b t ^ (1/32:ℝ)) :
    ∫ t, c t ∂χ ≤ (∫ t, a t ∂χ) ^ (31/32:ℝ) * (∫ t, b t ∂χ) ^ (1/32:ℝ) := by
  have h := holder_core χ ha0 hb0 ha hb
  exact (integral_mono hc h.1 hpt).trans h.2

private theorem highCost_mono {A1 A2 B1 B2 : ℝ} (hA1 : 0 ≤ A1) (hA : A1 ≤ A2)
    (hB1 : 0 ≤ B1) (hB : B1 ≤ B2) :
    A1 ^ (31/32:ℝ) * B1 ^ (1/32:ℝ) ≤ A2 ^ (31/32:ℝ) * B2 ^ (1/32:ℝ) :=
  mul_le_mul (Real.rpow_le_rpow hA1 hA (by norm_num)) (Real.rpow_le_rpow hB1 hB (by norm_num))
    (Real.rpow_nonneg hB1 _) (Real.rpow_nonneg (hA1.trans hA) _)

private theorem listAbs_eq_integral {Z : Type*} [MeasurableSpace Z] (χ : Measure Z)
    (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    SKSharp.UpperFlank.listAbs χ f = ∫ z, f z ∂χ := by
  unfold SKSharp.UpperFlank.listAbs
  congr 1
  funext z
  exact abs_of_nonneg (hf z)

private theorem moment_nonneg (D : SKUpper.Trial) (p : ℝ) (q : SKUpper.Level) :
    0 ≤ ∫ y, |SKUpper.centeredOverlap D q y| ^ p ∂(SKUpper.replicaLaw D q) :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem replica_holder (D : SKUpper.Trial) (q : SKUpper.Level) :
    ∫ y, |SKUpper.centeredOverlap D q y| ^ (97/32:ℝ) ∂(SKUpper.replicaLaw D q) ≤
      (∫ y, |SKUpper.centeredOverlap D q y| ^ (3:ℝ) ∂(SKUpper.replicaLaw D q)) ^ (31/32:ℝ) *
        (∫ y, |SKUpper.centeredOverlap D q y| ^ (4:ℝ) ∂(SKUpper.replicaLaw D q)) ^ (1/32:ℝ) := by
  have : IsProbabilityMeasure (SKUpper.replicaLaw D q) :=
    QuantitativePaper.vectorConditionalReplicaLaw_probability (n := D.N) D.profile.val D.β
      (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D) q
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ p : QuantitativePaper.Configuration D.N ×
      QuantitativePaper.Configuration D.N, |QuantitativePaper.overlap D.N p.1 p.2| ≤ K := by
    obtain ⟨K, hK⟩ := (Set.finite_range fun p : QuantitativePaper.Configuration D.N ×
      QuantitativePaper.Configuration D.N => |QuantitativePaper.overlap D.N p.1 p.2|).bddAbove
    exact ⟨K, fun p => hK ⟨p, rfl⟩⟩
  have hC : ∀ y : SKUpper.ForkSample D,
      |SKUpper.centeredOverlap D q y| ≤ K + |SKUpper.expectedSelfOverlap D q| := by
    intro y
    have h1 : |QuantitativePaper.overlap D.N y.2.1 y.2.2| ≤ K := hK (y.2.1, y.2.2)
    have h2 := abs_sub (QuantitativePaper.overlap D.N y.2.1 y.2.2)
      (SKUpper.expectedSelfOverlap D q)
    exact h2.trans (by linarith)
  have hmeasOv : Measurable (fun y : SKUpper.ForkSample D =>
      QuantitativePaper.overlap D.N y.2.1 y.2.2) :=
    (measurable_of_finite (fun p : QuantitativePaper.Configuration D.N ×
      QuantitativePaper.Configuration D.N => QuantitativePaper.overlap D.N p.1 p.2)).comp
      measurable_snd
  have hmeasC : Measurable (SKUpper.centeredOverlap D q) := hmeasOv.sub measurable_const
  have hint : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun y => |SKUpper.centeredOverlap D q y| ^ r) (SKUpper.replicaLaw D q) := by
    intro r hr
    refine (integrable_const ((K + |SKUpper.expectedSelfOverlap D q|) ^ r)).mono'
      ((continuous_abs.measurable.comp hmeasC).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hC y) hr
  have key := holder_core (SKUpper.replicaLaw D q)
    (a := fun y => |SKUpper.centeredOverlap D q y| ^ (3:ℝ))
    (b := fun y => |SKUpper.centeredOverlap D q y| ^ (4:ℝ))
    (fun y => Real.rpow_nonneg (abs_nonneg _) _) (fun y => Real.rpow_nonneg (abs_nonneg _) _)
    (hint 3 (by norm_num)) (hint 4 (by norm_num))
  have hid : (fun y => |SKUpper.centeredOverlap D q y| ^ (97/32:ℝ)) =
      (fun y => (|SKUpper.centeredOverlap D q y| ^ (3:ℝ)) ^ (31/32:ℝ) *
        (|SKUpper.centeredOverlap D q y| ^ (4:ℝ)) ^ (1/32:ℝ)) :=
    funext fun y => rpow_split _ (abs_nonneg _)
  rw [hid]
  exact key.2

public theorem ShellInterpolate : SKSharp.Shell.ShellInterpolateStatement := by
  unfold SKSharp.Shell.ShellInterpolateStatement SKSharp.Shell.Step
  intro s j
  filter_upwards [Filter.eventually_ge_atTop j] with k hk
  refine Filter.Eventually.of_forall (fun n x _ _ hP => ?_)
  obtain ⟨hB0, hT⟩ := hP
  have hB : SKSharp.Shell.Base x := hB0.1
  have hC1 : ∀ p ∈ insert (97/32:ℝ) SKSharp.Shell.low,
      Integrable (x.rMoment p) (SKSharp.Shell.ν x) := (show _ ∧ _ from hB0.2).1
  have hT3 : SKSharp.ShortBill x.η₀ (x.rMoment 3)
      ((j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M) := (show _ ∧ _ from hT).1
  have hT4 : SKSharp.ShortBill x.η₀ (x.rMoment 4) ((j:ℝ) * x.v * x.W ^ 4) :=
    (show _ ∧ _ from hT).2
  unfold SKSharp.ShortBill at hT3 hT4
  obtain ⟨hT3i, hT3b⟩ := hT3
  obtain ⟨hT4i, hT4b⟩ := hT4
  have hMpos : 0 < x.M := by
    have hβ : 0 < s.β := by linarith [s.beta]
    have hMv : 0 < x.M * x.v := by
      rw [hB.scale]
      exact div_pos (pow_pos hβ 2) (pow_pos (Set.mem_Ioc.mp hB.rad).1 3)
    nlinarith [hB.pos]
  have hcInt : Integrable (x.rMoment (97/32)) x.η₀ :=
    (hC1 (97/32) (Finset.mem_insert_self _ _)).mono_measure hB.cover
  have hI3 : ∫ q, x.rMoment 3 q ∂x.η₀ ≤ (j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M := by
    have h := hT3b
    rwa [listAbs_eq_integral x.η₀ (x.rMoment 3) (fun q => moment_nonneg x.D 3 q)] at h
  have hI4 : ∫ q, x.rMoment 4 q ∂x.η₀ ≤ (j:ℝ) * x.v * x.W ^ 4 := by
    have h := hT4b
    rwa [listAbs_eq_integral x.η₀ (x.rMoment 4) (fun q => moment_nonneg x.D 4 q)] at h
  have hbound := interp_bound x.η₀ (x.rMoment (97/32)) (x.rMoment 3) (x.rMoment 4) hcInt
    (fun q => moment_nonneg x.D 3 q) (fun q => moment_nonneg x.D 4 q) hT3i hT4i
    (fun q => replica_holder x.D q)
  have hA3 : 0 ≤ ∫ q, x.rMoment 3 q ∂x.η₀ := integral_nonneg fun q => moment_nonneg x.D 3 q
  have hA4 : 0 ≤ ∫ q, x.rMoment 4 q ∂x.η₀ := integral_nonneg fun q => moment_nonneg x.D 4 q
  have hjk : (j:ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr hk
  have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hkL : (j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M ≤ (k:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjk (sq_nonneg _)) hMpos.le
  have hkv : (j:ℝ) * x.v * x.W ^ 4 ≤ (k:ℝ) * x.v * x.W ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjk hB.pos.le) (by positivity)
  have hLnn : 0 ≤ (j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M :=
    div_nonneg (mul_nonneg hj0 (sq_nonneg _)) hMpos.le
  have hVnn : 0 ≤ (j:ℝ) * x.v * x.W ^ 4 :=
    mul_nonneg (mul_nonneg hj0 hB.pos.le) (by positivity)
  have hkLnn : 0 ≤ (k:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) hMpos.le
  refine ⟨hcInt, ?_⟩
  rw [listAbs_eq_integral x.η₀ (x.rMoment (97/32)) (fun q => moment_nonneg x.D (97/32) q)]
  unfold SKSharp.Shell.highCost
  calc ∫ q, x.rMoment (97/32) q ∂x.η₀
      ≤ (∫ q, x.rMoment 3 q ∂x.η₀) ^ (31/32:ℝ) * (∫ q, x.rMoment 4 q ∂x.η₀) ^ (1/32:ℝ) := hbound
    _ ≤ ((j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M) ^ (31/32:ℝ) *
          ((j:ℝ) * x.v * x.W ^ 4) ^ (1/32:ℝ) :=
        highCost_mono hA3 hI3 hA4 hI4
    _ ≤ ((k:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M) ^ (31/32:ℝ) *
          ((k:ℝ) * x.v * x.W ^ 4) ^ (1/32:ℝ) :=
        highCost_mono hLnn hkL hVnn hkv

end SKSharp.Short.Proofs
