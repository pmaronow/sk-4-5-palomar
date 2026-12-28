module
public import OldTail
public import OldWeight
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

open Set SpinGlass SpinGlass.Targets
open scoped BigOperators

namespace SKSharp.TwoCopy
noncomputable section

private def tailPairs (n : ℕ) (q : ℝ) : Finset (Config n × Config n) :=
  Finset.univ.filter fun p => q ≤ overlap n p.1 p.2

private theorem tailPairs_sum {n : ℕ} (f : Config n → ℝ) (q : ℝ) :
    (∑ p ∈ tailPairs n q, f p.1 * f p.2) =
      ∑ σ, ∑ τ, if q ≤ overlap n σ τ then f σ * f τ else 0 := by
  simp only [tailPairs, Finset.sum_filter, Fintype.sum_prod_type]

theorem tailMass_eq_oldWeight {n : ℕ} (β q : ℝ) (g : SKMeanBias.Couplings n) :
    tailMass β g q =
      ∑ σ, ∑ τ, if q ≤ overlap n σ τ then oldWeight β g σ * oldWeight β g τ else 0 := by
  classical
  let Z := SKMeanBias.partitionFunction β g
  let a (p : Config n × Config n) := Real.exp
    (SKMeanBias.hamiltonian β g p.1 + SKMeanBias.hamiltonian β g p.2)
  have h₁ (u : ℝ) : partition β g u =
      ∑ p : Config n × Config n, if overlap n p.1 p.2 = u then a p else 0 := by
    simp only [partition,a,Fintype.sum_prod_type]
  have hTerm (p : Config n × Config n) :
      (∑ u ∈ highOverlaps n q, if overlap n p.1 p.2 = u then a p else 0) =
        if q ≤ overlap n p.1 p.2 then a p else 0 := by
    have ha : overlap n p.1 p.2 ∈ attainableOverlaps n :=
      mem_attainableOverlaps.mpr ⟨p.1,p.2,rfl⟩
    simp only [Finset.sum_ite_eq,highOverlaps,Finset.mem_filter,ha,true_and]
  rw [← tailPairs_sum]
  unfold tailMass
  simp_rw [← Finset.sum_div, h₁]
  rw [Finset.sum_comm]
  simp_rw [hTerm,tailPairs,Finset.sum_filter,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hq : q ≤ overlap n p.1 p.2
  · simp only [ite_eq_left hq,oldWeight,a,Real.exp_add,mul_div_mul_comm,pow_two]
  · simp [hq]

private theorem hamiltonian_scale {n : ℕ} (β a : ℝ) (g : SKMeanBias.Couplings n) (σ : Config n) :
    SKMeanBias.hamiltonian (β*a) g σ = a * SKMeanBias.hamiltonian β g σ := by
  unfold SKMeanBias.hamiltonian
  ring

private theorem scaled_oldWeight_le {n : ℕ} (β a : ℝ) (g : SKMeanBias.Couplings n)
    (ha : a ≤ 1) (σ : Config n) :
    oldWeight (β*a) g σ ≤ (oldWeight β g σ)^a := by
  have hZ := partitionFunction_pos β g
  have hq (τ : Config n) : (oldWeight β g τ)^a =
      Real.exp (SKMeanBias.hamiltonian (β*a) g τ) / (SKMeanBias.partitionFunction β g)^a := by
    unfold oldWeight
    rw [Real.div_rpow (Real.exp_nonneg _) hZ.le, ← Real.exp_mul, hamiltonian_scale,mul_comm a]
  have hSum : (1:ℝ) ≤ ∑ τ : Config n, (oldWeight β g τ)^a := by
    rw [← oldWeight_sum β g]
    apply Finset.sum_le_sum
    intro τ _
    have hh := Real.rpow_le_rpow_of_exponent_ge (oldWeight_pos β g τ)
      (oldWeight_le_one β g τ) ha
    rwa [Real.rpow_one] at hh
  simp_rw [hq, ← Finset.sum_div] at hSum
  have hBase := (one_le_div (Real.rpow_pos_of_pos hZ a)).mp hSum
  rw [hq,oldWeight]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.rpow_pos_of_pos hZ _) hBase

private theorem sum_rpow_le_card_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, (f i)^a) ≤ (Fintype.card ι:ℝ)^(1-a) * (∑ i, f i)^a := by
  let c : ℝ := Fintype.card ι
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _ : ι, c⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  have h := (Real.concaveOn_rpow ha ha1).le_map_sum
    (t := Finset.univ) (w := fun _ : ι => c⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hc.le) hw (fun i _ => hf i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have hSum : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
  refine ((mul_le_mul_of_nonneg_left h hc.le).trans_eq ?_).trans' ?_
  · rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hSum,Real.inv_rpow hc.le,← mul_assoc,
      ← Real.rpow_neg hc.le]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc, sub_eq_add_neg]
  · exact le_of_eq (by field_simp)

private theorem scaled_tailMass_le {n : ℕ} (β q a : ℝ) (g : SKMeanBias.Couplings n)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    tailMass (β*a) g q ≤
      (Fintype.card (Config n × Config n):ℝ)^(1-a) * (tailMass β g q)^a := by
  classical
  let f (p : Config n × Config n) := if q ≤ overlap n p.1 p.2 then
    oldWeight β g p.1 * oldWeight β g p.2 else 0
  have hf (p : Config n × Config n) : 0 ≤ f p := by
    unfold f
    split
    · exact mul_nonneg (oldWeight_pos β g _).le (oldWeight_pos β g _).le
    · exact le_rfl
  have he : (∑ p, f p) = tailMass β g q := by
    rw [tailMass_eq_oldWeight]
    simp only [f,Fintype.sum_prod_type]
  rw [← he]
  refine le_trans ?_ (sum_rpow_le_card_mul ha ha1 f hf)
  rw [tailMass_eq_oldWeight]
  let G (p : Config n × Config n) := if q ≤ overlap n p.1 p.2 then
    oldWeight (β*a) g p.1 * oldWeight (β*a) g p.2 else 0
  change (∑ σ, ∑ τ, G (σ,τ)) ≤ _
  rw [← Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro p _
  unfold G f
  split_ifs with hq
  · rw [Real.mul_rpow (oldWeight_pos β g _).le (oldWeight_pos β g _).le]
    exact mul_le_mul (scaled_oldWeight_le β a g ha1 _) (scaled_oldWeight_le β a g ha1 _)
      (oldWeight_pos (β*a) g _).le (Real.rpow_nonneg (oldWeight_pos β g _).le _)
  · exact Real.rpow_nonneg le_rfl _

private theorem pair_cauchy {n : ℕ} (β q : ℝ) (g : SKMeanBias.Couplings n) (f : Config n → ℝ) :
    (∑ σ, ∑ τ, if q ≤ overlap n σ τ then f σ * f τ else 0) ≤
      Real.sqrt (tailMass β g q) * (∑ σ, (f σ)^2 / oldWeight β g σ) := by
  classical
  let S := tailPairs n q
  let x (p : Config n × Config n) := Real.sqrt (oldWeight β g p.1 * oldWeight β g p.2)
  let y (p : Config n × Config n) := (f p.1 * f p.2) / x p
  have hx (p : Config n × Config n) : 0 < x p :=
    Real.sqrt_pos.mpr (mul_pos (oldWeight_pos β g _) (oldWeight_pos β g _))
  have hxx (p : Config n × Config n) : (x p)^2 = oldWeight β g p.1 * oldWeight β g p.2 :=
    Real.sq_sqrt (mul_nonneg (oldWeight_pos β g _).le (oldWeight_pos β g _).le)
  have hxy (p : Config n × Config n) : x p * y p = f p.1 * f p.2 := by
    unfold y
    field_simp [(hx p).ne']
  have hyy (p : Config n × Config n) : (y p)^2 =
      (f p.1)^2 / oldWeight β g p.1 * ((f p.2)^2 / oldWeight β g p.2) := by
    simp only [y,div_pow,mul_pow,hxx,mul_div_mul_comm]
  have ht : (∑ p ∈ S, (x p)^2) = tailMass β g q := by
    rw [tailMass_eq_oldWeight, ← tailPairs_sum]
    exact Finset.sum_congr rfl fun p _ => hxx p
  let M := ∑ σ, (f σ)^2 / oldWeight β g σ
  have hM : 0 ≤ M := Finset.sum_nonneg fun σ _ => div_nonneg (sq_nonneg _) (oldWeight_pos β g σ).le
  have hTotal : (∑ p ∈ S, (y p)^2) ≤ M^2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => sq_nonneg (y p)).trans_eq ?_
    simp_rw [hyy]
    rw [Fintype.sum_prod_type]
    simp only [M, pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  rw [← tailPairs_sum]
  have h := Real.sum_mul_le_sqrt_mul_sqrt S x y
  simp_rw [hxy, ht] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTotal) (Real.sqrt_nonneg _))
    |>.trans_eq ?_
  rw [Real.sqrt_sq hM]

private theorem tail_sqrt_bound {n : ℕ} (β q t : ℝ) (g : SKMeanBias.Couplings n)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.sqrt (tailMass (β*Real.sqrt t) g q) ≤
      Real.exp ((n:ℝ)*(1-t)) * (tailMass β g q)^(Real.sqrt t/2) := by
  let a := Real.sqrt t
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr ht₁
  have hta : t ≤ a := by
    exact (Real.le_sqrt ht₀ ht₀).mpr (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)])
  have hMass : 0 ≤ tailMass β g q := by
    rw [tailMass_eq_oldWeight, ← tailPairs_sum]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (oldWeight_pos β g _).le (oldWeight_pos β g _).le
  have hCard : (Fintype.card (Config n × Config n):ℝ) = (2:ℝ)^(2*(n:ℝ)) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    push_cast
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    ring_nf
  refine (Real.sqrt_le_sqrt (scaled_tailMass_le β q a g ha ha1)).trans ?_
  rw [hCard, Real.sqrt_mul (Real.rpow_nonneg (by positivity) _),Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul hMass, show a*(1/2:ℝ) = a/2 by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hMass _)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hLog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (2*(n:ℝ)*((1-a)*(1/2:ℝ))) = (n:ℝ)*(1-a) := by ring
  rw [he, mul_comm (Real.log 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ha1) hLog).trans (sub_le_sub_left hta _)

theorem weighted_tail_le {n : ℕ} (β t q : ℝ) (g : SKMeanBias.Couplings n)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (f : Config n → ℝ) :
    (∑ σ, ∑ τ, if q ≤ overlap n σ τ then f σ*f τ else 0) ≤
      Real.exp ((n:ℝ)*(1-t)) * (tailMass β g q)^(Real.sqrt t/2) *
        (∑ σ, (f σ)^2 / oldWeight (β*Real.sqrt t) g σ) := by
  exact (pair_cauchy (β*Real.sqrt t) q g f).trans
    (mul_le_mul_of_nonneg_right (tail_sqrt_bound β q t g ht₀ ht₁)
      (Finset.sum_nonneg fun σ _ => div_nonneg (sq_nonneg _) (oldWeight_pos _ g σ).le))

end
end SKSharp.TwoCopy
