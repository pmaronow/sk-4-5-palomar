module
public import SKTest
public import Exit
public import SKUpper.Definitions.Local.V.SweepPhysical
public import FourPapersCommon.BoundedAffineConditionalVariance

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

variable {D : Trial} {a b : Level} {V : Point D → Field D.N}

def spin (D : Trial) (ω : Point D) := sweepSpin D ω
def x (D : Trial) (q : Level) (ω : Point D) := sweepMean D q ω
def residual (D : Trial) (q : Level) (ω : Point D) := spin D ω - x D q ω

theorem spinNorm (D : Trial) (ω : Point D) : ‖spin D ω‖ = 1 := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos (α := ℝ) |>.mpr D.positiveSize)
  change ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinVector ω.2‖ = 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),norm_spinVector,inv_mul_cancel₀ hs.ne']

theorem meanNorm (D : Trial) (q : Level) (ω : Point D) : ‖x D q ω‖ ≤ 1 := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos (α := ℝ) |>.mpr D.positiveSize)
  have h : ‖spinMean D q ω.1‖ ≤ Real.sqrt (D.N : ℝ) :=
    norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1.1 _
  change ‖(Real.sqrt D.N)⁻¹ • spinMean D q ω.1‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)).trans_eq (inv_mul_cancel₀ hs.ne')

theorem bridge (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hV : Measurable[past D b] V) (hv : ∀ ω, ‖V ω‖ ≤ 1) :
    (fun ω => score D V ω - physicalProjection D b (score D V) ω) =ᵐ[law D]
      fun ω => ⟪V ω,residual D b ω⟫_ℝ := by
  let U := fun (i : Fin D.N) (ω : Point D) => Paper.spinSign (ω.2 i)
  let S := fun ω => ∑ j : Fin D.N, V ω j * U j ω
  have hs : Measurable (fun z : Point D => (show Sample D from z)) :=
    fun _ h => h.nullMeasurableSet
  have hm (i : Fin D.N) : Measurable (U i) :=
    (measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).comp
      (measurable_snd.comp hs)
  have he := FourPapersCommon.condExp_bounded_random_linear (P := law D) (past D b)
    (pastLe hN ht b) (fun j ω => V ω j) U
    (fun j => ((EuclideanSpace.proj j).continuous.measurable.comp hV).stronglyMeasurable)
    hm 1 zero_le_one (fun j ω => (PiLp.norm_apply_le _ j).trans (hv ω))
    (fun j ω => by simp [U,Real.norm_eq_abs])
  have hc : ∀ᵐ ω ∂law D, ∀ j : Fin D.N,
      (law D)[U j|past D b] ω = spinMean D b ω.1 j :=
    ae_all_iff.mpr fun j => ((native.spin.1 D hN ht).2 b j j).2.2.1
  have hr : score D V = (Real.sqrt D.N)⁻¹ • S := by
    funext ω
    simp only [score,fieldDot,S,U,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  change (fun ω => score D V ω - (law D)[score D V|past D b] ω) =ᵐ[law D] _
  filter_upwards [he,hc,condExp_smul (μ := law D) (Real.sqrt D.N)⁻¹ S (past D b)]
    with ω hh hu hk
  change (law D)[S|past D b] ω = _ at hh
  rw [hr,hk,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hh,residual,
    inner_sub_right]
  change _ = ⟪V ω,(Real.sqrt D.N)⁻¹ • spinVector ω.2⟫_ℝ -
    ⟪V ω,(Real.sqrt D.N)⁻¹ • spinMean D b ω.1⟫_ℝ
  rw [inner_smul_right,inner_smul_right]
  simp only [S,U,hu,spinVector,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,mul_comm]

theorem unitNorm (D : Trial) (u : Field D.N) : ‖sweepUnit D u‖ ≤ 1 := by
  by_cases h : u = 0
  · simp [h,sweepUnit]
  rw [sweepUnit,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitMeas (hV : Measurable[past D a] V) :
    Measurable[past D a] (fun ω => sweepUnit D (V ω)) := by
  let _ : MeasurableSpace (Point D) := past D a
  exact hV.norm.inv.smul hV

theorem projectedMoment (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) {E : Set (Point D)} (hE : MeasurableSet[past D a] E)
    (k : ℕ) :
    (∫ ω in E, Exit.proj (V ω) (residual D b ω) ^ k ∂law D) ≤
      10 * k.factorial * (432 / elapsedClock D a b)^k * (law D).real E := by
  let U := fun ω => sweepUnit D (V ω)
  have hm : Measurable[past D a] U := unitMeas hV
  have hn : ∀ ω, ‖U ω‖ ≤ 1 := fun ω => unitNorm _ _
  refine le_trans (le_of_eq ?_) (moments hN ht hab hm (.of_forall hn) hE k)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (bridge hN ht (hm.mono (pastMono D hab.le) le_rfl) hn)]
    with ω hw
  change score D U ω - physicalProjection D b (score D U) ω = _ at hw
  rw [hw,pow_mul,Exit.proj]
  unfold U sweepUnit
  rw [real_inner_smul_left,div_pow,sq_abs,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]

theorem martingale (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    ∃ F : Filtration Level (inferInstance : MeasurableSpace (Point D)),
      (∀ q, F q = past D q) ∧ Martingale (x D) F (law D) := by
  obtain ⟨F,hF,_,_,_,hM,_⟩ := native.spin.2.2.2 D hN ht
  exact ⟨F,hF,hM.smul (Real.sqrt D.N)⁻¹⟩

theorem residualNorm (D : Trial) (q : Level) (ω : Point D) :
    ‖residual D q ω‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith only [spinNorm D ω,meanNorm D q ω])

theorem projIntegrable (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hV : Measurable[past D a] V) (b : Level) (k : ℕ) :
    Integrable (fun ω => Exit.proj (V ω) (residual D b ω) ^ k) (law D) := by
  obtain ⟨F,_,hF⟩ := martingale hN ht
  have hx := (hF.stronglyMeasurable b).mono (F.le b)
  have hs : Measurable (spin D) := by
    have h : Measurable (fun z : Point D => (show Sample D from z)) :=
      fun _ h => h.nullMeasurableSet
    exact (measurable_of_finite (fun σ : Configuration D.N =>
      (Real.sqrt D.N)⁻¹ • spinVector σ)).comp (measurable_snd.comp h)
  have hr : Measurable (residual D b) := hs.sub hx.measurable
  have hu := hV.mono (pastLe hN ht a) le_rfl
  have hm : Measurable (fun ω => Exit.proj (V ω) (residual D b ω) ^ k) :=
    ((((hu.inner (𝕜 := ℝ) hr).abs.div hu.norm).pow_const (2:ℕ)).pow_const k)
  apply Integrable.of_bound hm.aestronglyMeasurable (((2:ℝ)^2) ^ k)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ Exit.proj (V ω) (residual D b ω)^k by unfold Exit.proj; positivity)]
  unfold Exit.proj
  have h : |⟪V ω,residual D b ω⟫_ℝ| / ‖V ω‖ ≤ 2 := by
    by_cases h : V ω = 0
    · simp [h]
    rw [div_le_iff₀ (norm_pos_iff.mpr h),mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (residualNorm D b ω) (norm_nonneg _))
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h 2) _

theorem testPrice {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    10 * (k.factorial : ℝ) * (432 / T)^k ≤ (4320 * k / T)^k := by
  have hn : (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hh : (10:ℝ) ≤ 10^k :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hh hn (by positivity) (by positivity))
    (by positivity : 0 ≤ (432/T)^k)).trans_eq
      (by rw [← mul_pow,← mul_pow]; congr 1; ring)

theorem pathBound (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {q : ℕ → Level} (hq : Monotone q)
    {n k : ℕ} (hk : 2 ≤ k) (hab : q n < b) {W : ℝ} (hw : W ∈ Ioc (0:ℝ) 1)
    (B : Point D → ℝ) (hd : ∀ᵐ ω ∂law D, ∀ j ≤ n, ‖x D (q j) ω-x D (q 0) ω‖^2 ≤ B ω)
    (u : Point D → ℕ) (hu : ∀ᵐ ω ∂law D, u ω ≤ n) :
    (∫ ω, (max (2*|⟪x D (q (u ω)) ω-x D (q 0) ω,residual D b ω⟫_ℝ| -
        4*W-B ω) 0)^k ∂law D) ≤ (4320*k/(elapsedClock D (q n) b*W))^k := by
  let T := elapsedClock D (q n) b
  let L := 4320*k/(T*W^2)
  have hT : 0 < T := positive ht hab
  have hw' := hw.1
  have hL : 0 ≤ L := by unfold L; positivity
  have he : L*W^2 = 4320*k/T := by unfold L; field_simp
  have he' : 4320*k/(T*W) = L*W := by unfold L; field_simp
  obtain ⟨F,hF,hx⟩ := martingale hN ht
  let U : Filtration ℕ (inferInstance : MeasurableSpace (Point D)) :=
    ⟨fun j => F (q j),fun _ _ hij => F.mono (hq hij),fun _ => F.le _⟩
  let X := fun ω j => x D (q j) ω
  have hM : Martingale (fun j ω => X ω j) U (law D) :=
    ⟨fun j => hx.1 (q j),fun _ _ h => hx.2 _ _ (hq h)⟩
  have hn : ∀ j, ∀ᵐ ω ∂law D, ‖X ω j‖ ≤ 1 := fun _ => .of_forall (fun _ => meanNorm _ _ _)
  let E := fun i => {ω | W ≤ ‖X ω (i+1)-Exit.keep W (X ω) i‖}
  have hm (i : ℕ) (hi : i < n) : MeasurableSet[past D (q n)] (E i) := by
    have hh : MeasurableSet[U (i+1)] (E i) := measurableSet_le measurable_const
      (((hM.1 (i+1)).sub ((Exit.adapted W hM.1 i).mono (U.mono (Nat.le_succ i)))).norm.measurable)
    rw [← hF]
    exact U.mono (show i+1 ≤ n from hi) _ hh
  have ha (i : ℕ) (hi : i < n) := pastLe hN ht (q n) _ (hm i hi)
  have hpay (i : ℕ) : (fun ω => Exit.hit W (X ω) i) = (E i).indicator 1 := by
    classical
    ext ω
    simp only [Exit.hit,E,indicator,Pi.one_apply,mem_ofPred_eq]
  change _ ≤ (4320*k/(T*W))^k
  rw [he']
  refine Exit.uniform hw.1 hw.2 hL X (residual D b) hk (hn n)
    (.of_forall (residualNorm D b)) ?_ (fun i _ => Exit.martingaleGain W hM hn i) ?_ B hd u hu
  · intro i hi
    rw [hpay i]
    exact (integrable_const (1:ℝ)).indicator (ha i hi)
  intro i hi
  let V := fun ω => X ω (i+1)-X ω 0
  have hv : Measurable[past D (q n)] V := by
    rw [← hF]
    exact (((hM.1 (i+1)).mono (U.mono (show i+1 ≤ n from hi))).sub
      ((hM.1 0).mono (U.mono (Nat.zero_le _)))).measurable
  let A := fun ω => Exit.proj (V ω) (residual D b ω)^k
  have hA : (fun ω => Exit.paid W (X ω) (residual D b ω) k i) = (E i).indicator A := by
    ext ω
    rw [Exit.paid]
    by_cases h : ω ∈ E i
    · rw [indicator_of_mem h]
      change W ≤ ‖X ω (i+1)-Exit.keep W (X ω) i‖ at h
      rw [Exit.hit,ite_eq_left h,one_mul]
    rw [indicator_of_notMem h]
    change ¬ W ≤ ‖X ω (i+1)-Exit.keep W (X ω) i‖ at h
    rw [Exit.hit,ite_eq_right h,zero_mul]
  rw [hA,hpay i,integral_indicator (ha i hi),integral_indicator_one (ha i hi),he]
  exact ⟨(projIntegrable hN ht hv b k).indicator (ha i hi),
    (projectedMoment hN ht hab hv (hm i hi) k).trans
      (mul_le_mul_of_nonneg_right (testPrice hT hk) measureReal_nonneg)⟩

end
end SKSharp.Path
