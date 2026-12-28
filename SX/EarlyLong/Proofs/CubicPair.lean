module
public import SX.EarlyLong.Statements.Cubic
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

open private SKUpper.measurable_momentPower SKUpper.momentPower_bounds
  from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory SKSharp.Heat.Placement
open scoped Classical

private theorem rpow_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3:ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3:ℝ)) ^ 2 = x ^ (2/3:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem poly_a {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) : c ^ 2 * x ≤ x ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg hx hc) (sq_nonneg (x - c)), mul_nonneg (sq_nonneg x) hc]

private theorem poly_b {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) : c * x ^ 2 ≤ x ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg hx hc) (sq_nonneg (x - c)), mul_nonneg hx (sq_nonneg c)]

private theorem cbrt_le_two {x : ℝ} (h0 : 0 ≤ x) (h8 : x ≤ 8) : x ^ (1/3:ℝ) ≤ 2 := by
  have hy0 : 0 ≤ x ^ (1/3:ℝ) := Real.rpow_nonneg h0 _
  have hy3 : (x ^ (1/3:ℝ)) ^ 3 = x := rpow_third_cube h0
  have hpos : 0 < (x ^ (1/3:ℝ)) ^ 2 + 2 * x ^ (1/3:ℝ) + 4 := by
    nlinarith [sq_nonneg (x ^ (1/3:ℝ))]
  nlinarith [hpos]

private theorem integral_le_of_paid {ν : Measure SKUpper.Level} {f : SKUpper.Level → ℝ} {b : ℝ}
    (h : SKSharp.EL.Paid ν f b) : ∫ z, f z ∂ν ≤ b :=
  (le_abs_self _).trans (abs_integral_le_integral_abs.trans h.2)

private theorem slots_const {ν : Measure SKUpper.Level} [IsFiniteMeasure ν] (G : Times → ℝ) :
    ∀ (rest : List SKUpper.Level) (σ : Times),
      (∀ v ∈ rest, ∀ τ x, G (Function.update τ v x) = G τ) →
      integrateSlots ν G rest σ = ν.real Set.univ ^ rest.length * G σ := by
  intro rest
  induction rest with
  | nil =>
    intro σ _
    simp [integrateSlots]
  | cons v vs ih =>
    intro σ h
    have hin : ∀ x, integrateSlots ν G vs (Function.update σ v x)
        = ν.real Set.univ ^ vs.length * G σ := by
      intro x
      rw [ih (Function.update σ v x) (fun w hw τ y => h w (by simp [hw]) τ y),
        h v (by simp) σ x]
    simp only [integrateSlots, hin, integral_const, smul_eq_mul, List.length_cons]
    ring

private theorem slots_single {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    (φ : SKUpper.Level → ℝ) (t : SKUpper.Level) :
    ∀ (l : List SKUpper.Level), l.Nodup → t ∈ l → ∃ k : ℕ, ∀ σ : Times,
      integrateSlots ν (fun τ => φ (τ t)) l σ = ν.real Set.univ ^ k * ∫ r, φ r ∂ν := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp at h
  | cons u us ih =>
    intro hnd ht
    rw [List.nodup_cons] at hnd
    by_cases hut : t = u
    · refine ⟨us.length, fun σ => ?_⟩
      have hconst : ∀ v ∈ us, ∀ (τ : Times) (x : SKUpper.Level),
          (fun (τ : Times) => φ (τ t)) (Function.update τ v x) = (fun (τ : Times) => φ (τ t)) τ := by
        intro v hv τ x
        have hne : t ≠ v := fun h => hnd.1 (by rw [← hut, h]; exact hv)
        show φ (Function.update τ v x t) = φ (τ t)
        rw [Function.update_of_ne hne]
      have hin : ∀ r, integrateSlots ν (fun τ => φ (τ t)) us (Function.update σ u r)
          = ν.real Set.univ ^ us.length * φ r := by
        intro r
        rw [slots_const (ν := ν) (fun (τ : Times) => φ (τ t)) us _ hconst]
        simp [hut, Function.update_self]
      simp only [integrateSlots, hin, integral_const_mul]
    · have htus : t ∈ us := (List.mem_cons.mp ht).resolve_left hut
      obtain ⟨k, hk⟩ := ih hnd.2 htus
      refine ⟨k + 1, fun σ => ?_⟩
      have hin : ∀ r, integrateSlots ν (fun τ => φ (τ t)) us (Function.update σ u r)
          = ν.real Set.univ ^ k * ∫ r', φ r' ∂ν := fun r => hk _
      simp only [integrateSlots, hin, integral_const, smul_eq_mul]
      ring

private theorem slots_pair {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    (φ ψ : SKUpper.Level → ℝ) (u t : SKUpper.Level) :
    ∀ (l : List SKUpper.Level), l.Nodup → u ∈ l → t ∈ l → u ≠ t →
      ∃ k : ℕ, ∀ σ : Times,
        integrateSlots ν (fun τ => φ (τ u) * ψ (τ t)) l σ =
          ν.real Set.univ ^ k * ((∫ r, φ r ∂ν) * ∫ r, ψ r ∂ν) := by
  intro l
  induction l with
  | nil =>
    intro _ hu
    simp at hu
  | cons v vs ih =>
    intro hnd hu ht huv
    rw [List.nodup_cons] at hnd
    by_cases hvu : v = u
    · have htv : t ≠ v := fun h => huv (h.trans hvu).symm
      have htvs : t ∈ vs := (List.mem_cons.mp ht).resolve_left htv
      obtain ⟨k, hk⟩ := slots_single (ν := ν) ψ t vs hnd.2 htvs
      have hf : ∀ σ' : Times, integrateSlots ν (fun τ => φ (τ u) * ψ (τ t)) vs σ'
          = φ (σ' u) * (ν.real Set.univ ^ k * ∫ r, ψ r ∂ν) := by
        intro σ'
        rw [← hk σ']
        exact integrateSlots_factor ν vs (fun τ => φ (τ u)) (fun τ => ψ (τ t))
          (fun w hw τ r => by
            have hwu : u ≠ w := fun h => hnd.1 (by rw [hvu, h]; exact hw)
            simp only [Function.update_of_ne hwu]) σ'
      refine ⟨k, fun σ => ?_⟩
      simp only [integrateSlots, hf, hvu, Function.update_self, integral_mul_const]
      ring
    · by_cases hvt : v = t
      · have huvs : u ∈ vs := (List.mem_cons.mp hu).resolve_left (fun h => hvu h.symm)
        obtain ⟨k, hk⟩ := slots_single (ν := ν) φ u vs hnd.2 huvs
        have hfun : (fun (τ : Times) => φ (τ u) * ψ (τ t)) =
            (fun (τ : Times) => ψ (τ t) * φ (τ u)) :=
          funext fun τ => mul_comm _ _
        have hf : ∀ σ' : Times, integrateSlots ν (fun τ => φ (τ u) * ψ (τ t)) vs σ'
            = ψ (σ' t) * (ν.real Set.univ ^ k * ∫ r, φ r ∂ν) := by
          intro σ'
          rw [← hk σ', hfun]
          exact integrateSlots_factor ν vs (fun τ => ψ (τ t)) (fun τ => φ (τ u))
            (fun w hw τ r => by
              have hwt : t ≠ w := fun h => hnd.1 (by rw [hvt, h]; exact hw)
              simp only [Function.update_of_ne hwt]) σ'
        refine ⟨k, fun σ => ?_⟩
        simp only [integrateSlots, hf, hvt, Function.update_self, integral_mul_const]
        ring
      · have huvs : u ∈ vs := (List.mem_cons.mp hu).resolve_left (fun h => hvu h.symm)
        have htvs : t ∈ vs := (List.mem_cons.mp ht).resolve_left (fun h => hvt h.symm)
        obtain ⟨k, hk⟩ := ih hnd.2 huvs htvs huv
        refine ⟨k + 1, fun σ => ?_⟩
        have hin : ∀ r, integrateSlots ν (fun τ => φ (τ u) * ψ (τ t)) vs (Function.update σ v r)
            = ν.real Set.univ ^ k * ((∫ r', φ r' ∂ν) * ∫ r', ψ r' ∂ν) := fun r => hk _
        simp only [integrateSlots, hin, integral_const, smul_eq_mul]
        ring

private theorem regular_pair (ψ : SKUpper.Level → ℝ) (hm : Measurable ψ)
    (hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 2) (u t : SKUpper.Level) :
    SKSharp.Heat.Placement.Regular (fun σ : Times => ψ (σ u) ^ 2 * ψ (σ t)) := by
  refine ⟨((hm.pow_const 2).comp (measurable_pi_apply u)).mul
    (hm.comp (measurable_pi_apply t)), 8, by norm_num, fun σ => ?_⟩
  obtain ⟨h1, h2⟩ := hb (σ u)
  obtain ⟨h3, h4⟩ := hb (σ t)
  show ‖ψ (σ u) ^ 2 * ψ (σ t)‖ ≤ 8
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h3)]
  have ha2 : ψ (σ u) ^ 2 ≤ 4 := by nlinarith
  calc ψ (σ u) ^ 2 * ψ (σ t) ≤ 4 * ψ (σ t) := mul_le_mul_of_nonneg_right ha2 h3
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ = 8 := by norm_num

public theorem CubicPair : SKSharp.EL.CubicPairStatement := by
  intro s _ B hB p l hl hp u hu t ht
  have : IsFiniteMeasure (SKUpper.freeMeasure s.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite s.D.profile.val s.D.s

  have hcub_nn : ∀ z : SKUpper.Level, 0 ≤ SKSharp.EL.cubeThird s z :=
    fun z => (SKUpper.momentPower_bounds s.D z .overlap 3).1
  have hcub_le : ∀ z : SKUpper.Level, SKSharp.EL.cubeThird s z ≤ 8 := fun z =>
    (SKUpper.momentPower_bounds s.D z .overlap 3).2.trans (by norm_num)
  have hψm : Measurable (SKSharp.EL.cubeRoot s) :=
    (SKUpper.measurable_momentPower s.D .overlap 3).pow_const (1/3:ℝ)
  have hψnn : ∀ z, 0 ≤ SKSharp.EL.cubeRoot s z := fun z => Real.rpow_nonneg (hcub_nn z) _
  have hψle : ∀ z, SKSharp.EL.cubeRoot s z ≤ 2 := fun z => cbrt_le_two (hcub_nn z) (hcub_le z)
  have hc3 : ∀ z, SKSharp.EL.cubeRoot s z ^ 3 = SKSharp.EL.cubeThird s z :=
    fun z => rpow_third_cube (hcub_nn z)

  have hB0 : 0 ≤ B := hB.pos
  have h1 : ∫ z, SKSharp.EL.cubeRoot s z ∂(SKUpper.freeMeasure s.D) ≤ B ^ (1/3:ℝ) :=
    integral_le_of_paid hB.first
  have h2 : ∫ z, SKSharp.EL.cubeRoot s z ^ 2 ∂(SKUpper.freeMeasure s.D) ≤ B ^ (2/3:ℝ) :=
    integral_le_of_paid hB.second
  have hI1 : 0 ≤ ∫ z, SKSharp.EL.cubeRoot s z ∂(SKUpper.freeMeasure s.D) :=
    integral_nonneg hψnn
  have hI2 : 0 ≤ ∫ z, SKSharp.EL.cubeRoot s z ^ 2 ∂(SKUpper.freeMeasure s.D) :=
    integral_nonneg fun z => sq_nonneg _
  have hmass : (SKUpper.freeMeasure s.D).real Set.univ ≤ 1 := by
    rw [Measure.real, SKUpper.freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [s.D.floorRange.2])]
    linarith [s.D.floorRange.1]
  have hmass0 : 0 ≤ (SKUpper.freeMeasure s.D).real Set.univ := measureReal_nonneg
  have hX0 : 0 ≤ B ^ (1/3:ℝ) := Real.rpow_nonneg hB0 _
  have hX3 : (B ^ (1/3:ℝ)) ^ 3 = B := rpow_third_cube hB0
  have hX2 : B ^ (2/3:ℝ) = (B ^ (1/3:ℝ)) ^ 2 := (rpow_third_sq hB0).symm
  have hJ : ∫ z, SKSharp.EL.cubeRoot s z ^ 2 ∂(SKUpper.freeMeasure s.D) ≤ (B ^ (1/3:ℝ)) ^ 2 :=
    h2.trans_eq hX2
  have hX3' : (B ^ (1/3:ℝ)) ^ 2 * B ^ (1/3:ℝ) = B :=
    (by ring : (B ^ (1/3:ℝ)) ^ 2 * B ^ (1/3:ℝ) = (B ^ (1/3:ℝ)) ^ 3).trans hX3

  have hreg : SKSharp.Heat.Placement.Regular (SKSharp.EL.cubeMixed s u t) :=
    regular_pair (SKSharp.EL.cubeRoot s) hψm (fun z => ⟨hψnn z, hψle z⟩) u t
  refine ⟨hreg, ?_⟩

  have hu' : u = p ∨ u ∈ l := by
    simpa [SKSharp.EL.cubeSlots] using hu
  have ht' : t ≠ u ∧ (t = p ∨ t ∈ l) := by
    simpa [SKSharp.EL.cubeSlots] using ht
  have hpne : ∀ w ∈ l, p ≠ w := fun w hw h => hp (by rw [h]; exact hw)
  have hmk : ∀ k : ℕ, (SKUpper.freeMeasure s.D).real Set.univ ^ k ≤ 1 := fun k =>
    pow_le_one₀ hmass0 hmass
  by_cases hup : u = p
  ·
    have htl : t ∈ l := ht'.2.resolve_left (fun h => ht'.1 (h.trans hup.symm))
    obtain ⟨k, hk⟩ := slots_single (ν := SKUpper.freeMeasure s.D) (SKSharp.EL.cubeRoot s) t l hl htl
    have hA : ∀ w ∈ l, ∀ (τ : Times) (r : SKUpper.Level),
        (fun τ => SKSharp.EL.cubeRoot s (τ p) ^ 2) (Function.update τ w r) =
          (fun τ => SKSharp.EL.cubeRoot s (τ p) ^ 2) τ := fun w hw τ r => by
      simp only [Function.update_of_ne (hpne w hw)]
    have hfac := integrateSlots_factor (SKUpper.freeMeasure s.D) l
      (fun τ => SKSharp.EL.cubeRoot s (τ p) ^ 2) (fun τ => SKSharp.EL.cubeRoot s (τ t)) hA id
    have hk' : integrateSlots (SKUpper.freeMeasure s.D) (fun τ => SKSharp.EL.cubeRoot s (τ t)) l id
        = (SKUpper.freeMeasure s.D).real Set.univ ^ k * ∫ r, SKSharp.EL.cubeRoot s r ∂(SKUpper.freeMeasure s.D) :=
      hk id
    have hval : integrateSlots (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id
        = SKSharp.EL.cubeRoot s p ^ 2 *
          ((SKUpper.freeMeasure s.D).real Set.univ ^ k * ∫ r, SKSharp.EL.cubeRoot s r ∂(SKUpper.freeMeasure s.D)) := by
      have e : SKSharp.EL.cubeMixed s u t =
          fun τ => SKSharp.EL.cubeRoot s (τ p) ^ 2 * SKSharp.EL.cubeRoot s (τ t) := by
        subst hup
        rfl
      rw [e]
      exact hfac.trans (by simp only [hk', id_eq])
    rw [hval]
    have hv1 : (SKUpper.freeMeasure s.D).real Set.univ ^ k *
        ∫ r, SKSharp.EL.cubeRoot s r ∂(SKUpper.freeMeasure s.D) ≤ B ^ (1/3:ℝ) :=
      (mul_le_of_le_one_left hI1 (hmk k)).trans h1
    have hv2 := mul_le_mul_of_nonneg_left hv1 (sq_nonneg (SKSharp.EL.cubeRoot s p))
    have hv3 := poly_a hX0 (hψnn p)
    have hc := hc3 p
    linarith [hv2, hv3, hX3, hc]
  · by_cases htp : t = p
    ·
      have hul : u ∈ l := hu'.resolve_left hup
      obtain ⟨k, hk⟩ := slots_single (ν := SKUpper.freeMeasure s.D)
        (fun z => SKSharp.EL.cubeRoot s z ^ 2) u l hl hul
      have hA : ∀ w ∈ l, ∀ (τ : Times) (r : SKUpper.Level),
          (fun τ => SKSharp.EL.cubeRoot s (τ p)) (Function.update τ w r) =
            (fun τ => SKSharp.EL.cubeRoot s (τ p)) τ := fun w hw τ r => by
        simp only [Function.update_of_ne (hpne w hw)]
      have hfac := integrateSlots_factor (SKUpper.freeMeasure s.D) l
        (fun τ => SKSharp.EL.cubeRoot s (τ p)) (fun τ => SKSharp.EL.cubeRoot s (τ u) ^ 2) hA id
      have hk' : integrateSlots (SKUpper.freeMeasure s.D) (fun τ => SKSharp.EL.cubeRoot s (τ u) ^ 2) l id
          = (SKUpper.freeMeasure s.D).real Set.univ ^ k * ∫ r, SKSharp.EL.cubeRoot s r ^ 2 ∂(SKUpper.freeMeasure s.D) :=
        hk id
      have hval : integrateSlots (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id
          = SKSharp.EL.cubeRoot s p *
            ((SKUpper.freeMeasure s.D).real Set.univ ^ k *
              ∫ r, SKSharp.EL.cubeRoot s r ^ 2 ∂(SKUpper.freeMeasure s.D)) := by
        have e : SKSharp.EL.cubeMixed s u t =
            fun τ => SKSharp.EL.cubeRoot s (τ p) * SKSharp.EL.cubeRoot s (τ u) ^ 2 := by
          subst htp
          funext τ
          simp only [SKSharp.EL.cubeMixed]
          ring
        rw [e]
        exact hfac.trans (by simp only [hk', id_eq])
      rw [hval]
      have hv1 : (SKUpper.freeMeasure s.D).real Set.univ ^ k *
          ∫ r, SKSharp.EL.cubeRoot s r ^ 2 ∂(SKUpper.freeMeasure s.D) ≤ (B ^ (1/3:ℝ)) ^ 2 :=
        (mul_le_of_le_one_left hI2 (hmk k)).trans hJ
      have hv2 := mul_le_mul_of_nonneg_left hv1 (hψnn p)
      have hv3 : SKSharp.EL.cubeRoot s p * (B ^ (1/3:ℝ)) ^ 2 ≤ (B ^ (1/3:ℝ)) ^ 3 + SKSharp.EL.cubeRoot s p ^ 3 :=
        poly_b hX0 (hψnn p)
      have hc := hc3 p
      linarith [hv2, hv3, hX3, hc]
    ·
      have hul : u ∈ l := hu'.resolve_left hup
      have htl : t ∈ l := ht'.2.resolve_left htp
      obtain ⟨k, hk⟩ := slots_pair (ν := SKUpper.freeMeasure s.D)
        (fun z => SKSharp.EL.cubeRoot s z ^ 2) (SKSharp.EL.cubeRoot s)
        u t l hl hul htl (fun h => ht'.1 h.symm)
      have hv : integrateSlots (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id
          = (SKUpper.freeMeasure s.D).real Set.univ ^ k *
            ((∫ r, SKSharp.EL.cubeRoot s r ^ 2 ∂(SKUpper.freeMeasure s.D)) *
              ∫ r, SKSharp.EL.cubeRoot s r ∂(SKUpper.freeMeasure s.D)) := hk id
      rw [hv]
      have hP := mul_le_of_le_one_left (mul_nonneg hI2 hI1) (hmk k)
      have hQ := mul_le_mul hJ h1 hI1 (sq_nonneg _)
      have hR := hcub_nn p
      linarith [hP, hQ, hX3', hR]

end SKSharp.EarlyLong.Proofs
