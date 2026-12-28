module
public import SX.Short.Statements.Mixed
public import EnergyDrawThermalLaw
public import SX.Short.Statements.MeanCore
public import EnergyThermalConditional
public import UQEarlierPrice

namespace SKSharp.Short.Proofs

section MeanBaseInline
open MeasureTheory Set Filter SKUpper
open scoped Classical

private theorem meanBase_measurable_cdfBand (D : Trial) (j : ℕ)
    (hc : Continuous fun q : Level => cdf D q) : MeasurableSet (cdfBand D j) := by
  dsimp only [cdfBand]
  simp only [Set.ofPred_and, Set.ofPred_or]
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc.measurable).inter
    ((measurableSet_lt hc.measurable measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hc.measurable measurable_const))))

private theorem MeanBase : SKSharp.Mean.BaseStatement := by
  intro s n x
  obtain ⟨_, hclock, hmass, hle₁, hle₂, hres, hae, _⟩ := x.geometry
  obtain ⟨_, _, _, ⟨e, he⟩, hφ, _⟩ := hclock
  have hvar : varianceMap x.D = e := funext fun q => (he q).symm
  have hvc : Continuous (varianceMap x.D) := by
    rw [hvar]
    exact e.continuous
  have hcc : Continuous fun q : Level => cdf x.D q := hmass.2.2.2.1
  have hsub : x.η₀ ≤ freeMeasure x.D := hres.trans Measure.restrict_le_self
  have hreal : x.η₀.real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass x.D hsub
  have hat : ∀ q : Level, x.η₀ {q} = 0 := by
    intro q
    have h := Measure.le_iff'.1 hsub {q}
    rw [SKSharp.Heat.Placement.trialFree_atomless x.D hφ hmass q] at h
    exact le_zero_iff.1 h
  have hS : MeasurableSet (hardNear x.D x.i s.K.far ∩ physicalInterior) := by
    have hq : Measurable fun q : Level => (q : ℝ) := continuous_subtype_val.measurable
    have hvR : Measurable fun q : Level => (varianceMap x.D q : ℝ) :=
      (continuous_subtype_val.comp hvc).measurable
    have hband : MeasurableSet (cdfBand x.D x.i) := meanBase_measurable_cdfBand x.D x.i hcc
    have hvset : MeasurableSet {q : Level | (varianceMap x.D q : ℝ) ≤ s.K.far * x.v} :=
      measurableSet_le hvR measurable_const
    have hpi : MeasurableSet physicalInterior :=
      (measurableSet_lt measurable_const hq).inter (measurableSet_lt hq measurable_const)
    exact ((hband.inter hvset)).inter hpi
  have hcarrier : ∀ᵐ p ∂x.η₀, p ∈ hardNear x.D x.i s.K.far ∩ physicalInterior := by
    have h1 := ae_mono hres
    exact h1 (ae_restrict_mem hS)
  have hsupp : ∀ᵐ p ∂x.η₀, p ∈ freeSupport x.D := ae_mono hsub Measure.support_mem_ae
  have hv0 : 0 ≤ x.v := by
    unfold ShortCase.v bandValue
    exact mul_nonneg (by positivity) (le_of_lt x.D.floorRange.1)
  unfold SKSharp.Mean.Base
  refine ⟨hreal, hat, ?_⟩
  filter_upwards [hcarrier, hsupp] with p h1 h2
  refine ⟨⟨h1.2, h2⟩, ?_⟩
  obtain ⟨hc, hvm⟩ := h1.1
  obtain ⟨_, hcv, hcases⟩ := hc
  have hcdf : cdf x.D p ≤ 2 * x.v := by
    rcases hcases with h | ⟨h2v, h⟩
    · exact h.le
    · rw [h]; exact h2v.le
  have hvm' : (varianceMap x.D p : ℝ) ≤ |s.K.far| * x.v :=
    hvm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hv0)
  have hexp : (2 + |s.K.far|) * x.v = 2 * x.v + |s.K.far| * x.v := by ring
  rw [hexp]
  linarith

end MeanBaseInline

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open UpperFlank BudgetScale Heat Heat.Sites Heat.Placement Heat.MarkedNames
open SKSharp.Path Thermal

private theorem shortBand_mem_iff {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  constructor
  · rintro ⟨_, hlo, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlo, hhi⟩
    · exact ⟨hlo, by rw [heq]; exact h⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨hlo.trans (Paper.parisiCDF_le_one ..), hlo, Or.inl hhi⟩

private theorem shortBand_borel (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have hm : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  rw [show cdfBand D j = {q : Level |
      bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j} from
    Set.ext fun _ => shortBand_mem_iff]
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

private theorem shortBand_mass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (shortBand_borel D j),
    Measure.restrict_apply (hq (shortBand_borel D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(shortBand_mem_iff.mp hb).2, D.floorRange.1, hc]⟩

private theorem shortEta_le_band {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    x.η₀ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) := by
  obtain ⟨_, _, _, _, _, hnear, _, _⟩ := x.geometry
  have hsets : hardNear x.D x.i s.K.far ∩ physicalInterior ⊆ cdfBand x.D x.i :=
    fun _ h => h.1.1
  exact hnear.trans (Measure.restrict_mono hsets le_rfl)

private theorem shortEta_mass {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    x.η₀.real univ ≤ 2 * x.v := by
  let ν := (freeMeasure x.D).restrict (cdfBand x.D x.i)
  have hfreeFinite : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hdom : x.η₀ ≤ ν := shortEta_le_band x
  have hmass : x.η₀.real univ ≤ ν.real univ := by
    unfold Measure.real
    have hνtop : ν univ ≠ ⊤ := by
      apply ne_top_of_le_ne_top (measure_ne_top (freeMeasure x.D) univ)
      exact Measure.restrict_le_self univ
    exact ENNReal.toReal_mono hνtop (hdom univ)
  exact hmass.trans (shortBand_mass x.D x.i)

private theorem shortCarrier_meas (D : Trial) :
    MeasurableSet (physicalInterior ∩ freeSupport D) := by
  have h0 : MeasurableSet {q : Level | (0 : ℝ) < (q : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have h1 : MeasurableSet {q : Level | (q : ℝ) < 1} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  exact h0.inter h1 |>.inter (Measure.isClosed_support (μ := freeMeasure D)).measurableSet

private theorem shortChart_domain (D : Trial) {p : Level}
    (hp : p ∈ physicalInterior ∩ freeSupport D) :
    ((fun _ : Fin 0 => p), p) ∈ jointDomain D 0 (· ≤ ·) := by
  obtain ⟨hpi, hsup⟩ := hp
  show (List.ofFn (fun _ : Fin 0 => p) ++ [p]).Pairwise (· ≤ ·) ∧
    ∀ q ∈ List.ofFn (fun _ : Fin 0 => p) ++ [p],
      q ∈ Ioo (0 : Level) 1 ∩ freeSupport D
  refine ⟨by simp, ?_⟩
  intro q hq
  simp only [List.ofFn_zero, List.nil_append, List.mem_singleton] at hq
  rw [hq]
  have hp' : p ∈ Ioo (0 : Level) 1 := by
    exact ⟨by exact_mod_cast hpi.1, by exact_mod_cast hpi.2⟩
  exact ⟨hp', hsup⟩

private theorem shortResidual_aesm {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (borel : ShortResidualBorelStatement) (lim : ShortReplacementLimitStatement)
    (f : ShortFrame x) (i j : ℕ) (hij : i ≠ j) (aug : Bool) (c : ShortLocation) :
    AEStronglyMeasurable
      (fun q : Level => shortResidual f ((fun _ : Fin 0 => q), q) (fun _ => 1) i j aug c) x.η₀ := by
  let E : Set Level := physicalInterior ∩ freeSupport x.D
  let G : JointTest 0 x.D.N := fun _ => 1
  let U := {t ∈ jointDomain x.D 0 (· ≤ ·) | ∀ l, t.1 l < t.2}
  let V := {H : JointTest 0 x.D.N | shortTieIgnores x.D H}
  have hG : shortTieIgnores x.D G := fun _ _ _ => rfl
  have hB : Measurable (fun y : ↥(U ×ˢ V) =>
      shortResidual f y.val.1 y.val.2 i j aug c) := by
    simpa only [U, V] using (borel lim f 0 i j hij aug c)
  have hchart : Continuous (fun q : Level => ((fun _ : Fin 0 => q), q)) :=
    (continuous_pi fun _ => continuous_id).prodMk continuous_id
  have hψ : Measurable (fun q : Level => (((fun _ : Fin 0 => q), q), G)) :=
    (hchart.prodMk continuous_const).measurable
  have hmap : Measurable (fun q : E =>
      (⟨(((fun _ : Fin 0 => q.1), q.1), G),
        ⟨(show ((fun _ : Fin 0 => q.1), q.1) ∈ U from ⟨shortChart_domain x.D q.2, by
          intro l
          exact Fin.elim0 l⟩),
          (show G ∈ V from hG)⟩⟩ : ↥(U ×ˢ V))) :=
    (hψ.comp measurable_subtype_coe).subtype_mk
  have hbase := MeanBase x
  have hE : ∀ᵐ q ∂x.η₀, q ∈ E := (hbase.2.2).mono fun q hq => hq.1
  have hmeas : MeasurableSet E := shortCarrier_meas x.D
  let F : E → ℝ := fun q => shortResidual f ((fun _ : Fin 0 => q.1), q.1) G i j aug c
  have hF : Measurable F := by
    have h := hB.comp hmap
    exact h
  have hext : Measurable (Function.extend (Subtype.val : E → Level) F (fun _ => (0:ℝ))) :=
    (MeasurableEmbedding.subtype_coe hmeas).measurable_extend hF measurable_const
  refine hext.aestronglyMeasurable.congr ?_
  filter_upwards [hE] with q hq
  have key := Subtype.val_injective.extend_apply F (fun _ => (0:ℝ)) ⟨q, hq⟩
  exact key

private theorem shortThermal_nonneg (D : Trial) (q : Level) :
    0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _

private theorem shortEnergy_const_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (q : Level) :
    shortEnergy x.D ((fun _ : Fin 0 => q), q) (fun _ => 1) = physicalThermalSquare x.D q := by
  have hside : ∀ ω, jointSideAverage x.D ((fun _ : Fin 0 => q), q)
      (fun y => ((fun _ => (1:ℝ)) y)^2) ω = 1 := by
    intro ω
    have hK := (comb (jointPast (fun _ : Fin 0 => q))).trialSideKernel_markov x.D
    have hP : IsProbabilityMeasure
        ((comb (jointPast (fun _ : Fin 0 => q))).trialSideKernel x.D ω) :=
      hK.isProbabilityMeasure ω
    unfold jointSideAverage
    simp only [one_pow]
    rw [integral_const, probReal_univ, one_smul]
  have hN : 2 ≤ x.D.N := by
    rw [f.size]
    have := f.hm
    omega
  unfold shortEnergy
  calc
    _ = ∫ ω, Energy.drawThermal x.D q ω ∂Path.law x.D := by
      refine integral_congr_ae ?_
      filter_upwards [Energy.drawThermal_eq x.D hN f.ht.1 q] with ω hω
      rw [hside, one_mul, hω]
    _ = physicalThermalSquare x.D q := Energy.drawThermal_integral_eq x.D q

private theorem shortClockMass_pos {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) : 0 < x.M := by
  have hN : (0 : ℝ) < (x.D.N : ℝ) := by exact_mod_cast x.D.positiveSize
  have hβ : 0 < x.D.β := x.D.positiveBeta
  have hρ : 0 < x.D.ρ := f.ht.1
  show 0 < (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
  exact mul_pos hN (mul_pos (pow_pos hβ 2) hρ)

private theorem shortBand_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.v := by
  show 0 < (2:ℝ) ^ x.i * x.D.s
  exact mul_pos (pow_pos (by norm_num) _) x.D.floorRange.1

private theorem alg_cancel {k A M v : ℝ} (hM : 0 < M) (hv : 0 < v) :
    v * (k * A / (M * v)) = k * A / M := by
  field_simp

private theorem alg_root {k A M : ℝ} (hk : 0 ≤ k) (hA : 0 < A) (hM : 0 < M) :
    Real.sqrt (k * A ^ (6/5:ℝ) / M) * Real.sqrt (2 * k * A ^ (1/10:ℝ) / M) =
      Real.sqrt 2 * (k * A ^ (13/20:ℝ) / M) := by
  have hY : 0 ≤ k * A ^ (13/20:ℝ) / M := by positivity
  have hpow : A ^ (6/5:ℝ) * A ^ (1/10:ℝ) = A ^ (13/20:ℝ) * A ^ (13/20:ℝ) := by
    rw [← Real.rpow_add hA, ← Real.rpow_add hA]
    norm_num
  have hprod : k * A ^ (6/5:ℝ) / M * (2 * k * A ^ (1/10:ℝ) / M) =
      2 * (k * A ^ (13/20:ℝ) / M) ^ 2 := by
    have : k * A ^ (6/5:ℝ) / M * (2 * k * A ^ (1/10:ℝ) / M) =
        2 * k ^ 2 * (A ^ (6/5:ℝ) * A ^ (1/10:ℝ)) / M ^ 2 := by
      field_simp
    rw [this, hpow]
    field_simp
  rw [← Real.sqrt_mul (by positivity), hprod, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hY]

private theorem alg_final {k A M R : ℝ} (hA : 0 < A) (hX : 0 ≤ k * A ^ (13/20:ℝ) / M)
    (hR : R ≤ A ^ (1/4:ℝ)) :
    R * (k * A ^ (13/20:ℝ) / M) ≤ k * A ^ (9/10:ℝ) / M := by
  calc R * (k * A ^ (13/20:ℝ) / M) ≤ A ^ (1/4:ℝ) * (k * A ^ (13/20:ℝ) / M) :=
        mul_le_mul_of_nonneg_right hR hX
    _ = k * (A ^ (1/4:ℝ) * A ^ (13/20:ℝ)) / M := by ring
    _ = k * A ^ (9/10:ℝ) / M := by
        rw [← Real.rpow_add hA]
        norm_num

private theorem root_le {R A : ℝ} (hR : 0 ≤ R) (h : R ^ 4 ≤ A) : R ≤ A ^ (1/4:ℝ) := by
  have h1 := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ R ^ 4) h (by norm_num : (0:ℝ) ≤ 1/4)
  have h2 : (R ^ 4) ^ (1/4:ℝ) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num
  rw [h2] at h1
  exact h1

public theorem ShortMeanTransfer : SKSharp.ShortMeanTransferStatement := by
  intro borel lim arms c kern s
  obtain ⟨a, ha⟩ := kern s.β s.beta
  have hC : 0 ≤ (2 : ℝ) ^ a := by positivity
  set B : ℝ := 2 + |s.K.far| with hBdef
  have hB0 : 0 ≤ B := by positivity
  set R : ℝ := (2 : ℝ) ^ a * B + (2 : ℝ) ^ a * 2 * Real.sqrt 2 with hRdef
  have hR0 : 0 ≤ R := by positivity
  set K : ℕ := Nat.ceil (R ^ 4) with hKdef
  filter_upwards [arms s, eventually_ge_atTop K] with k hk hkK
  filter_upwards [hk] with n hn
  intro x hx f
  obtain ⟨hShock, hBefore, hAfter, hPath⟩ := hn x hx f
  intro i hi j hj hij aug
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hRA : R ^ 4 ≤ x.A := by
    have h1 : R ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    linarith
  have hA14 : R ≤ x.A ^ (1 / 4 : ℝ) := root_le hR0 hRA
  have hMpos : 0 < x.M := shortClockMass_pos f
  have hvpos : 0 < x.v := shortBand_pos x
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hLnonneg : 0 ≤ x.pathScale k := by
    unfold ShortCase.pathScale
    positivity
  have hX : 0 ≤ (k:ℝ) * x.A ^ (13/20:ℝ) / x.M := by positivity
  have : IsFiniteMeasure x.η₀ := x.finiteBase
  set T := physicalThermalSquare x.D with hTdef
  have hTn : ∀ q, 0 ≤ T q := shortThermal_nonneg x.D
  have hShockInt : Integrable T x.η₀ := hShock.1
  have hShockBound : (∫ q, T q ∂x.η₀) ≤ x.shock k := by
    have h := hShock.2
    unfold listAbs at h
    have he : (fun z => |T z|) = T := funext fun z => abs_of_nonneg (hTn z)
    rw [he] at h
    exact h
  have hThermalNonneg : 0 ≤ᵐ[x.η₀] T := ae_of_all _ hTn
  have hSqrtInt : Integrable (fun q => Real.sqrt (T q)) x.η₀ := by
    refine Integrable.mono' (hShockInt.add (integrable_const 1))
      hShockInt.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hq := hTn q
    show Real.sqrt (T q) ≤ T q + 1
    nlinarith [Real.sq_sqrt hq, sq_nonneg (Real.sqrt (T q) - 1)]
  have hshock0 : 0 ≤ x.shock k := by
    unfold ShortCase.shock
    positivity
  have hShockV : x.v * x.shock k = (k:ℝ) * x.A ^ (1/10:ℝ) / x.M := by
    unfold ShortCase.shock
    exact alg_cancel hMpos hvpos
  have hSqrtBound :
      (∫ q, Real.sqrt (T q) ∂x.η₀) ≤
        Real.sqrt (2 * (k : ℝ) * x.A ^ (1 / 10 : ℝ) / x.M) := by
    calc
      _ ≤ Real.sqrt (∫ q, T q ∂x.η₀) * Real.sqrt (x.η₀.real univ) :=
        UpperFlank.sqrt_thermal_integral hShockInt hThermalNonneg
      _ ≤ Real.sqrt (x.shock k) * Real.sqrt (2 * x.v) :=
        mul_le_mul (Real.sqrt_le_sqrt hShockBound) (Real.sqrt_le_sqrt (shortEta_mass x))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (x.shock k * (2 * x.v)) := (Real.sqrt_mul hshock0 _).symm
      _ = Real.sqrt (2 * (k : ℝ) * x.A ^ (1 / 10 : ℝ) / x.M) := by
        congr 1
        rw [show x.shock k * (2 * x.v) = 2 * (x.v * x.shock k) by ring, hShockV]
        ring
  have hroot : Real.sqrt (x.pathScale k) *
      Real.sqrt (2 * (k : ℝ) * x.A ^ (1 / 10 : ℝ) / x.M) =
      Real.sqrt 2 * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) := by
    unfold ShortCase.pathScale
    exact alg_root hk0 hA0 hMpos
  obtain ⟨_, _, hcarrier⟩ := MeanBase x
  have hFae := shortResidual_aesm borel lim f i j hij aug c
  let E := fun q : Level =>
    ((2 : ℝ) ^ a * B * x.v) * T q +
      ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * Real.sqrt (T q)
  have hEInt : Integrable E x.η₀ :=
    (hShockInt.const_mul _).add (hSqrtInt.const_mul _)
  have hE0 : ∀ q, 0 ≤ E q := by
    intro q
    have := hTn q
    positivity
  have hPoint : ∀ᵐ q ∂x.η₀,
      |shortResidual f ((fun _ : Fin 0 => q), q) (fun _ => 1) i j aug c| ≤ E q := by
    filter_upwards [hcarrier, hBefore, hAfter, hPath] with q hbase hbef haft hpath
    obtain ⟨hcarrierq, hgain⟩ := hbase
    have hdom := shortChart_domain x.D hcarrierq
    have hKernel := ha f x.time.2.1 0 ((fun _ : Fin 0 => q), q) hdom (fun l => Fin.elim0 l)
      (fun _ => 1) (fun _ _ _ => rfl) (x.pathScale k) hLnonneg hpath i hi j hj hij aug
    rw [shortEnergy_const_eq f q, show a * (0 + 1) ^ 2 = a by ring] at hKernel
    have hS0 : 0 ≤ (2:ℝ) ^ a * Real.sqrt (T q) := by positivity
    have hT1 := hTn q
    have h2T : 0 ≤ (2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k) * Real.sqrt (T q) := by
      positivity
    have h1T : 0 ≤ (2 : ℝ) ^ a * B * x.v * T q := by positivity
    refine hKernel.trans ?_
    cases c with
    | prescribed =>
      have hzero : shortArm x.D ((fun _ : Fin 0 => q), q) (x.pathScale k) .prescribed = 0 := by
        simp [shortArm]
      rw [hzero, mul_zero]
      exact hE0 q
    | added =>
      have hvar0 : 0 ≤ (varianceMap x.D q : ℝ) := (varianceMap x.D q).property.1
      have harm : shortArm x.D ((fun _ : Fin 0 => q), q) (x.pathScale k) .added ≤
          B * x.v * Real.sqrt (T q) :=
        mul_le_mul_of_nonneg_right hgain (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (T q) * Real.sqrt (T q) = T q := Real.mul_self_sqrt hT1
      calc _ ≤ (2:ℝ) ^ a * Real.sqrt (T q) * (B * x.v * Real.sqrt (T q)) :=
            mul_le_mul_of_nonneg_left harm hS0
        _ = (2 : ℝ) ^ a * B * x.v * (Real.sqrt (T q) * Real.sqrt (T q)) := by ring
        _ = (2 : ℝ) ^ a * B * x.v * T q := by rw [hsq]
        _ ≤ E q := by
          show _ ≤ ((2 : ℝ) ^ a * B * x.v) * T q +
            ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * Real.sqrt (T q)
          linarith
    | freshBefore =>
      have harm : shortArm x.D ((fun _ : Fin 0 => q), q) (x.pathScale k) .freshBefore ≤
          2 * Real.sqrt (x.pathScale k) := by
        have h := hbef.2
        have h0 := Real.sqrt_nonneg (x.pathScale k)
        show (∫ z in Iio q, Real.sqrt (exteriorResidualEnergy x.D z q) ∂freeMeasure x.D) ≤ _
        linarith
      calc _ ≤ (2:ℝ) ^ a * Real.sqrt (T q) * (2 * Real.sqrt (x.pathScale k)) :=
            mul_le_mul_of_nonneg_left harm hS0
        _ = (2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k) * Real.sqrt (T q) := by ring
        _ ≤ E q := by
          show _ ≤ ((2 : ℝ) ^ a * B * x.v) * T q +
            ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * Real.sqrt (T q)
          linarith
    | after =>
      have harm : shortArm x.D ((fun _ : Fin 0 => q), q) (x.pathScale k) .after ≤
          2 * Real.sqrt (x.pathScale k) := by
        have h := haft.2
        show Real.sqrt (x.pathScale k) +
          (∫ z in Ioi q, Real.sqrt (physicalThermalSquare x.D z) ∂freeMeasure x.D) ≤ _
        linarith
      calc _ ≤ (2:ℝ) ^ a * Real.sqrt (T q) * (2 * Real.sqrt (x.pathScale k)) :=
            mul_le_mul_of_nonneg_left harm hS0
        _ = (2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k) * Real.sqrt (T q) := by ring
        _ ≤ E q := by
          show _ ≤ ((2 : ℝ) ^ a * B * x.v) * T q +
            ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * Real.sqrt (T q)
          linarith
  have hFInt : Integrable
      (fun q : Level => shortResidual f ((fun _ : Fin 0 => q), q) (fun _ => 1) i j aug c)
      x.η₀ := by
    refine hEInt.mono' hFae ?_
    filter_upwards [hPoint] with q hq
    rw [Real.norm_eq_abs]
    exact hq
  refine ⟨hFInt, ?_⟩
  have hlist : listAbs x.η₀
      (fun q : Level => shortResidual f ((fun _ : Fin 0 => q), q) (fun _ => 1) i j aug c) ≤
        ∫ q, E q ∂x.η₀ := by
    unfold listAbs
    exact integral_mono_ae hFInt.abs hEInt hPoint
  refine hlist.trans ?_
  have hApow : x.A ^ (1 / 10 : ℝ) ≤ x.A ^ (13 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hint : (∫ q, E q ∂x.η₀) =
      ((2 : ℝ) ^ a * B * x.v) * (∫ q, T q ∂x.η₀) +
        ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * (∫ q, Real.sqrt (T q) ∂x.η₀) := by
    show (∫ q, (((2 : ℝ) ^ a * B * x.v) * T q +
      ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * Real.sqrt (T q)) ∂x.η₀) = _
    rw [integral_add (hShockInt.const_mul _) (hSqrtInt.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hint]
  have h1 : ((2 : ℝ) ^ a * B * x.v) * (∫ q, T q ∂x.η₀) ≤
      (2 : ℝ) ^ a * B * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) := by
    calc _ ≤ ((2 : ℝ) ^ a * B * x.v) * x.shock k :=
          mul_le_mul_of_nonneg_left hShockBound (by positivity)
      _ = (2 : ℝ) ^ a * B * (x.v * x.shock k) := by ring
      _ = (2 : ℝ) ^ a * B * ((k:ℝ) * x.A ^ (1/10:ℝ) / x.M) := by rw [hShockV]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ hMpos.le
        exact mul_le_mul_of_nonneg_left hApow hk0
  have h2 : ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) * (∫ q, Real.sqrt (T q) ∂x.η₀) ≤
      (2 : ℝ) ^ a * 2 * Real.sqrt 2 * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) := by
    calc _ ≤ ((2 : ℝ) ^ a * 2 * Real.sqrt (x.pathScale k)) *
          Real.sqrt (2 * (k : ℝ) * x.A ^ (1 / 10 : ℝ) / x.M) :=
          mul_le_mul_of_nonneg_left hSqrtBound (by positivity)
      _ = (2 : ℝ) ^ a * 2 * (Real.sqrt (x.pathScale k) *
          Real.sqrt (2 * (k : ℝ) * x.A ^ (1 / 10 : ℝ) / x.M)) := by ring
      _ = _ := by rw [hroot]; ring
  have hfin := alg_final hA0 hX hA14
  have hsum : (2 : ℝ) ^ a * B * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) +
      (2 : ℝ) ^ a * 2 * Real.sqrt 2 * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) =
      R * ((k:ℝ) * x.A ^ (13/20:ℝ) / x.M) := by
    rw [hRdef]; ring
  show _ ≤ (k:ℝ) * x.A ^ (9/10:ℝ) / x.M
  linarith

end SKSharp.Short.Proofs
