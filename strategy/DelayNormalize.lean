module
public import PathCeiling

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

def factor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (u M : ℝ) (Z : Ω → ℝ) :=
  (∫ ω, Z ω ∂P)/u + u^(n+1)*M

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z W : Ω → ℝ} {n : ℕ} {u M : ℝ}

structure Mark (P : Measure Ω) (Z : Ω → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  measurable : AEStronglyMeasurable Z P
  range : ∀ᵐ ω ∂P, Z ω ∈ Icc (0:ℝ) M

omit [IsProbabilityMeasure P] in
lemma Mark.nonneg (h : Mark P Z M) : 0 ≤ ∫ ω, Z ω ∂P :=
  integral_nonneg_of_ae (h.range.mono fun _ hω => hω.1)

lemma Mark.bounded (h : Mark P Z M) : MemLp Z ⊤ P := by
  refine MemLp.of_bound h.measurable M ?_
  filter_upwards [h.range] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

omit [IsProbabilityMeasure P] in
lemma Mark.positive (h : Mark P Z M) (hu : 0 < u) (n : ℕ) :
    0 < factor P n u M Z := add_pos_of_nonneg_of_pos
  (div_nonneg h.nonneg hu.le) (mul_pos (pow_pos hu _) h.pos)

lemma Mark.normalize (h : Mark P Z M) (hu : 0 < u) (n : ℕ) :
    ∃ W, Dual P n W ∧ Z =ᵐ[P] fun ω => factor P n u M Z * W ω^(n+1) := by
  let R := factor P n u M Z
  let W := fun ω => (Z ω / R)^(((n+1:ℕ):ℝ)⁻¹)
  have hr : 0 < R := h.positive hu n
  have hs : u^(n+1)*M ≤ R := le_add_of_nonneg_left (div_nonneg h.nonneg hu.le)
  have hb : ∀ᵐ ω ∂P, W ω ∈ Icc (0:ℝ) u⁻¹ ∧ Z ω = R*W ω^(n+1) := by
    filter_upwards [h.range] with ω hω
    have h0 := div_nonneg hω.1 hr.le
    have hw : 0 ≤ W ω := Real.rpow_nonneg h0 _
    have he : W ω ^ (n+1) = Z ω / R := Real.rpow_inv_natCast_pow h0 (by omega)
    refine ⟨⟨hw,(pow_le_pow_iff_left₀ hw (inv_nonneg.mpr hu.le) (Nat.succ_ne_zero n)).mp ?_⟩,?_⟩
    · rw [he,inv_pow,div_le_iff₀ hr,le_inv_mul_iff₀ (pow_pos hu _)]
      exact (mul_le_mul_of_nonneg_left hω.2 (pow_nonneg hu.le _)).trans hs
    rw [he,mul_div_cancel₀ _ hr.ne']
  have hm : AEStronglyMeasurable W P :=
    ((h.measurable.aemeasurable.div_const R).pow_const _).aestronglyMeasurable
  have hw : MemLp W ⊤ P := by
    apply MemLp.of_bound hm u⁻¹
    filter_upwards [hb] with ω hω
    rw [Real.norm_of_nonneg hω.1.1]
    exact hω.1.2
  refine ⟨W,⟨hw,hb.mono fun _ hω => hω.1.1,?_⟩,hb.mono fun _ hω => hω.2⟩
  have hi := h.bounded.integrable le_top
  apply le_trans (b := ∫ ω, Z ω/u/R ∂P)
  · refine integral_mono_ae ((Power.boundedPow hw _).integrable le_top)
      ((hi.div_const _).div_const _) ?_
    filter_upwards [hb] with ω hω
    rw [pow_succ _ (n+1),hω.2,div_right_comm,mul_div_cancel_left₀ _ hr.ne',div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hω.1.2 (pow_nonneg hω.1.1 _)
  rw [integral_div,integral_div,div_le_iff₀ hr,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hu.le _) h.pos.le)

omit [IsProbabilityMeasure P] in
lemma mark_pair {R : ℝ} (he : Z =ᵐ[P] fun ω => R * W ω^(n+1)) (F : Ω → ℝ) :
    (∫ ω, F ω * Z ω ∂P) = R * pairing P n F W := by
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  rw [hω,mul_left_comm]

omit [IsProbabilityMeasure P] in
lemma mark_mass {R : ℝ} (he : Z =ᵐ[P] fun ω => R * W ω^(n+1)) :
    (∫ ω, Z ω ∂P) = R * ∫ ω, W ω^(n+1) ∂P :=
  (integral_congr_ae he).trans (integral_const_mul _ _)

end
end SKSharp.Delay
