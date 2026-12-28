module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Thermal SKSharp.Path SKSharp.Heat.Cubic
open CompactShape CompactTree SKSharp.Heat.Placement Cavity MarkedNames

private theorem tp_amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * (y * z) ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

private theorem tp_pointwise {a b c α β γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    a * (b * c) ≤ α * β * γ / 3 * (a ^ 3 / α ^ 3 + b ^ 3 / β ^ 3 + c ^ 3 / γ ^ 3) := by
  have hα' : α ≠ 0 := hα.ne'
  have hβ' : β ≠ 0 := hβ.ne'
  have hγ' : γ ≠ 0 := hγ.ne'
  have key := tp_amgm3 (div_nonneg ha hα.le) (div_nonneg hb hβ.le) (div_nonneg hc hγ.le)
  have e1 : a * (b * c) = α * β * γ * (a / α * (b / β * (c / γ))) := by
    field_simp
  have e2 : a ^ 3 / α ^ 3 + b ^ 3 / β ^ 3 + c ^ 3 / γ ^ 3
      = (a / α) ^ 3 + (b / β) ^ 3 + (c / γ) ^ 3 := by
    simp only [div_pow]
  rw [e1, e2]
  calc α * β * γ * (a / α * (b / β * (c / γ)))
      ≤ α * β * γ * (((a / α) ^ 3 + (b / β) ^ 3 + (c / γ) ^ 3) / 3) :=
        mul_le_mul_of_nonneg_left key (mul_pos (mul_pos hα hβ) hγ).le
    _ = α * β * γ / 3 * ((a / α) ^ 3 + (b / β) ^ 3 + (c / γ) ^ 3) := by ring

private theorem tp_holder3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g f₁ f₂ f₃ : Ω → ℝ) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ ω, |g ω| ≤ C)
    (h₁ : Integrable (fun ω => |f₁ ω| ^ 3) μ) (h₂ : Integrable (fun ω => |f₂ ω| ^ 3) μ)
    (h₃ : Integrable (fun ω => |f₃ ω| ^ 3) μ)
    (hint : Integrable (fun ω => g ω * (f₁ ω * (f₂ ω * f₃ ω))) μ) :
    |∫ ω, g ω * (f₁ ω * (f₂ ω * f₃ ω)) ∂μ| ≤
      C * ((∫ ω, |f₁ ω| ^ 3 ∂μ) ^ (1 / 3 : ℝ) * (∫ ω, |f₂ ω| ^ 3 ∂μ) ^ (1 / 3 : ℝ) *
        (∫ ω, |f₃ ω| ^ 3 ∂μ) ^ (1 / 3 : ℝ)) := by
  have degen : ∀ f : Ω → ℝ, Integrable (fun ω => |f ω| ^ 3) μ →
      ∫ ω, |f ω| ^ 3 ∂μ = 0 → ∀ᵐ ω ∂μ, f ω = 0 := by
    intro f hf h0
    have h := (integral_eq_zero_iff_of_nonneg (fun ω => by positivity) hf).mp h0
    filter_upwards [h] with ω hω
    have h3 : |f ω| ^ 3 = 0 := hω
    exact abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0)).mp h3)
  by_cases hzero : (∫ ω, |f₁ ω| ^ 3 ∂μ) = 0 ∨ (∫ ω, |f₂ ω| ^ 3 ∂μ) = 0 ∨
      (∫ ω, |f₃ ω| ^ 3 ∂μ) = 0
  · have hae : (fun ω => g ω * (f₁ ω * (f₂ ω * f₃ ω))) =ᵐ[μ] 0 := by
      rcases hzero with h | h | h
      · filter_upwards [degen f₁ h₁ h] with ω hω
        simp [hω]
      · filter_upwards [degen f₂ h₂ h] with ω hω
        simp [hω]
      · filter_upwards [degen f₃ h₃ h] with ω hω
        simp [hω]
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero, abs_zero]
    rcases hzero with h | h | h <;> rw [h, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] <;>
      simp
  · have hA' : (∫ ω, |f₁ ω| ^ 3 ∂μ) ≠ 0 := fun h => hzero (Or.inl h)
    have hB' : (∫ ω, |f₂ ω| ^ 3 ∂μ) ≠ 0 := fun h => hzero (Or.inr (Or.inl h))
    have hC' : (∫ ω, |f₃ ω| ^ 3 ∂μ) ≠ 0 := fun h => hzero (Or.inr (Or.inr h))
    have hA0 : 0 ≤ ∫ ω, |f₁ ω| ^ 3 ∂μ := integral_nonneg fun ω => by positivity
    have hB0 : 0 ≤ ∫ ω, |f₂ ω| ^ 3 ∂μ := integral_nonneg fun ω => by positivity
    have hC0 : 0 ≤ ∫ ω, |f₃ ω| ^ 3 ∂μ := integral_nonneg fun ω => by positivity
    have hAp : 0 < ∫ ω, |f₁ ω| ^ 3 ∂μ := lt_of_le_of_ne hA0 (Ne.symm hA')
    have hBp : 0 < ∫ ω, |f₂ ω| ^ 3 ∂μ := lt_of_le_of_ne hB0 (Ne.symm hB')
    have hCp : 0 < ∫ ω, |f₃ ω| ^ 3 ∂μ := lt_of_le_of_ne hC0 (Ne.symm hC')
    have cube : ∀ x : ℝ, 0 < x → (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    set A := ∫ ω, |f₁ ω| ^ 3 ∂μ with hAdef
    set B := ∫ ω, |f₂ ω| ^ 3 ∂μ with hBdef
    set Cc := ∫ ω, |f₃ ω| ^ 3 ∂μ with hCdef
    have hαp : 0 < A ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hAp _
    have hβp : 0 < B ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hBp _
    have hγp : 0 < Cc ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hCp _
    have hα3 : (A ^ (1 / 3 : ℝ)) ^ 3 = A := cube A hAp
    have hβ3 : (B ^ (1 / 3 : ℝ)) ^ 3 = B := cube B hBp
    have hγ3 : (Cc ^ (1 / 3 : ℝ)) ^ 3 = Cc := cube Cc hCp
    set α := A ^ (1 / 3 : ℝ) with hαdef
    set β := B ^ (1 / 3 : ℝ) with hβdef
    set γ := Cc ^ (1 / 3 : ℝ) with hγdef
    have hpt : ∀ ω, |g ω * (f₁ ω * (f₂ ω * f₃ ω))| ≤
        C * (α * β * γ / 3) * (|f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B + |f₃ ω| ^ 3 / Cc) := by
      intro ω
      have h1 : |g ω * (f₁ ω * (f₂ ω * f₃ ω))| ≤ C * (|f₁ ω| * (|f₂ ω| * |f₃ ω|)) := by
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg ω) (by positivity)
      have h2 := tp_pointwise (abs_nonneg (f₁ ω)) (abs_nonneg (f₂ ω)) (abs_nonneg (f₃ ω))
        hαp hβp hγp
      rw [hα3, hβ3, hγ3] at h2
      calc |g ω * (f₁ ω * (f₂ ω * f₃ ω))| ≤ C * (|f₁ ω| * (|f₂ ω| * |f₃ ω|)) := h1
        _ ≤ C * (α * β * γ / 3 * (|f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B + |f₃ ω| ^ 3 / Cc)) :=
          mul_le_mul_of_nonneg_left h2 hC
        _ = C * (α * β * γ / 3) * (|f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B + |f₃ ω| ^ 3 / Cc) := by ring
    have i1 : Integrable (fun ω => |f₁ ω| ^ 3 / A) μ := h₁.div_const A
    have i2 : Integrable (fun ω => |f₂ ω| ^ 3 / B) μ := h₂.div_const B
    have i3 : Integrable (fun ω => |f₃ ω| ^ 3 / Cc) μ := h₃.div_const Cc
    have i12 : Integrable (fun ω => |f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B) μ := i1.add i2
    have hint' : Integrable (fun ω => C * (α * β * γ / 3) *
        (|f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B + |f₃ ω| ^ 3 / Cc)) μ :=
      ((i12.add i3)).const_mul _
    have eA : (∫ ω, |f₁ ω| ^ 3 ∂μ) / A = 1 := div_self hAp.ne'
    have eB : (∫ ω, |f₂ ω| ^ 3 ∂μ) / B = 1 := div_self hBp.ne'
    have eC : (∫ ω, |f₃ ω| ^ 3 ∂μ) / Cc = 1 := div_self hCp.ne'
    calc |∫ ω, g ω * (f₁ ω * (f₂ ω * f₃ ω)) ∂μ|
        ≤ ∫ ω, |g ω * (f₁ ω * (f₂ ω * f₃ ω))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * (α * β * γ / 3) *
          (|f₁ ω| ^ 3 / A + |f₂ ω| ^ 3 / B + |f₃ ω| ^ 3 / Cc) ∂μ :=
          integral_mono hint.abs hint' (fun ω => hpt ω)
      _ = C * (α * β * γ / 3) *
          ((∫ ω, |f₁ ω| ^ 3 ∂μ) / A + (∫ ω, |f₂ ω| ^ 3 ∂μ) / B + (∫ ω, |f₃ ω| ^ 3 ∂μ) / Cc) := by
          rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2, integral_div,
            integral_div, integral_div]
      _ = C * (α * β * γ) := by
          rw [eA, eB, eC]; ring

public theorem TaylorPhysical : SKSharp.Long.Taylor.PhysicalStatement := by
  intro d hd t hcut z hz I hI T hTo hTl
  dsimp only
  have hseed : ∀ w, |SKSharp.Long.Taylor.seed d z w| ≤ 2 * d.H := (hcut z hz).2.1
  have hH : 0 < d.H := hd.signs.2.2.2.1
  have hν : ∀ q, freeMeasure d.D {q} = 0 := hd.noAtoms
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hs⟩
    exact productMoment_shareLeaf_zero d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) T I hi hs
  by_cases hsh : ∃ i ∈ I, SKSharp.Long.Taylor.shared T i
  · obtain ⟨i, hi, hs⟩ := hsh
    rw [productMoment_shareLeaf_zero d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) T I hi hs,
      abs_zero]
    exact mul_nonneg (by linarith)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  · have hsh' : ∀ i ∈ I, ¬ SKSharp.Long.Taylor.shared T i := fun i hi hs => hsh ⟨i, hi, hs⟩
    clear hsh
    obtain ⟨x, y, k, hxy, hxk, hyk, rfl⟩ := Finset.card_eq_three.mp hI
    have hnot : x ∉ ({y, k} : Labels) := by simp [hxy, hxk]
    have hxmem : x ∈ ({x, y, k} : Labels) := by simp
    have hymem : y ∈ ({x, y, k} : Labels) := by simp
    have hkmem : k ∈ ({x, y, k} : Labels) := by simp
    let U := (shapeOf T).1
    let K := spinLaw (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s U (shapeOf T).2
    let _ := outcomeSingleton (S := Configuration d.D.N) U
    have : IsProbabilityMeasure K := spinLaw_probability _ _ _ _ _
    have hFl : ∀ i ∈ ({x, y, k} : Labels),
        ∫ ω, |markedFluctuation d.D i T (readName U ω)| ^ 3 ∂K =
          SKSharp.Long.Taylor.m d 3 (SKSharp.Long.Taylor.markedLevel T i) := by
      intro i hi
      have hns : ¬ T.shareLeaf (mark i false) (mark i true) := hsh' i hi
      have hF := fluctuationTest_read d.D d.hm d.size d.ht d.hc hν T hTo hTl hi
        (fun u => |u| ^ 3) (by norm_num)
      simp only [hns, ↓reduceIte] at hF
      exact hF
    have hPM : productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) {x, y, k} T =
        ∫ ω, SKSharp.Long.Taylor.seed d z (old (readName U ω)) *
          (markedFluctuation d.D x T (readName U ω) *
            (markedFluctuation d.D y T (readName U ω) * markedFluctuation d.D k T (readName U ω)))
          ∂K := by
      show ∫ ω, SKSharp.Long.Taylor.seed d z (old (readName U ω)) *
          ∏ i ∈ ({x, y, k} : Labels), markedFluctuation d.D i T (readName U ω) ∂K = _
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [Finset.prod_insert hnot, Finset.prod_pair hyk]
    have hg : ∀ ω, |SKSharp.Long.Taylor.seed d z (old (readName U ω))| ≤ 2 * d.H :=
      fun ω => hseed _
    have hC : (0:ℝ) ≤ 2 * d.H := by linarith
    have h1 : Integrable (fun ω => |markedFluctuation d.D x T (readName U ω)| ^ 3) K :=
      Integrable.of_finite
    have h2 : Integrable (fun ω => |markedFluctuation d.D y T (readName U ω)| ^ 3) K :=
      Integrable.of_finite
    have h3 : Integrable (fun ω => |markedFluctuation d.D k T (readName U ω)| ^ 3) K :=
      Integrable.of_finite
    have hint : Integrable (fun ω => SKSharp.Long.Taylor.seed d z (old (readName U ω)) *
        (markedFluctuation d.D x T (readName U ω) *
          (markedFluctuation d.D y T (readName U ω) * markedFluctuation d.D k T (readName U ω))))
        K := Integrable.of_finite
    have H := tp_holder3 K (fun ω => SKSharp.Long.Taylor.seed d z (old (readName U ω)))
      (fun ω => markedFluctuation d.D x T (readName U ω))
      (fun ω => markedFluctuation d.D y T (readName U ω))
      (fun ω => markedFluctuation d.D k T (readName U ω)) hC hg h1 h2 h3 hint
    rw [hPM]
    refine H.trans_eq ?_
    rw [Finset.prod_insert hnot, Finset.prod_pair hyk, hFl x hxmem, hFl y hymem,
      hFl k hkmem]
    ring

end SKSharp.Long.Proofs
