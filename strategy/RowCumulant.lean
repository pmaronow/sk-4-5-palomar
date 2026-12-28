module
public import RowJet

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Finset

abbrev ScalarMoment := Bool → Labels → ℝ

def cumulant (m : ScalarMoment) (A : Labels) : ℝ :=
  A.strongInductionOn (p := fun _ => ℝ) fun V rec =>
    m true V - ∑ S ∈ (V.powerset.erase V).attach,
      rec S.1 (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp S.2).2,(mem_erase.mp S.2).1⟩) * m false (V \ S.1)

variable (m : ScalarMoment)

lemma cumulant_eq (A : Labels) :
    cumulant m A = m true A -
      ∑ S ∈ A.powerset.erase A, cumulant m S * m false (A \ S) := by
  conv_lhs =>
    unfold cumulant
    rw [strongInductionOn_eq]
  rw [← sum_attach (A.powerset.erase A) (fun S => cumulant m S * m false (A \ S))]
  rfl

theorem separate (h : m false ∅ = 1) (A : Labels) :
    m true A = ∑ S ∈ A.powerset, cumulant m S * m false (A \ S) := by
  rw [← sum_erase_add A.powerset _ (mem_powerset.mpr (Subset.refl A)),
    show A \ A = ∅ by simp, h, mul_one]
  exact (sub_eq_iff_eq_add'.mp (cumulant_eq m A).symm)

lemma cumulant_congr {m m' : ScalarMoment} {A : Labels}
    (h : ∀ b S, S ⊆ A → m b S = m' b S) : cumulant m A = cumulant m' A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rw [cumulant_eq,cumulant_eq m',h true _ (Subset.refl A)]
    congr 1
    refine sum_congr rfl fun S hs => ?_
    have hS := mem_powerset.mp (mem_erase.mp hs).2
    rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,(mem_erase.mp hs).1⟩)
        (fun b U hU => h b U (hU.trans hS)),h false _ sdiff_subset]

@[simp] lemma cumulant_empty : cumulant m ∅ = m true ∅ := by
  rw [cumulant_eq]
  simp

lemma cumulant_one (i : ℕ) :
    cumulant m {i} = m true {i} - m true ∅ * m false {i} := by
  have h : ({i} : Labels).powerset.erase {i} = {∅} := by
    rw [← insert_empty_eq, powerset_insert]
    ext S
    simp only [mem_erase,mem_union,mem_image,mem_powerset,mem_singleton]
    simp
    have hn : ({i} : Labels) ≠ ∅ := by simp
    grind
  rw [cumulant_eq,h]
  simp

lemma cumulant_two (i j : ℕ) (hij : i ≠ j) :
    cumulant m {i,j} =
      m true {i,j} - m true ∅ * m false {i,j} -
      cumulant m {i} * m false {j} - cumulant m {j} * m false {i} := by
  have h : ({i,j} : Labels).powerset.erase {i,j} = {∅,{i},{j}} := by
    have h1 : ({j} : Labels).powerset = {∅,{j}} := by
      rw [← insert_empty_eq, powerset_insert]
      simp
    rw [powerset_insert,h1]
    ext S
    simp only [mem_erase,mem_union,mem_image,mem_insert,mem_singleton]
    constructor
    · rintro ⟨he,h|⟨t,ht,rfl⟩⟩
      · exact h.imp_right Or.inr
      · rcases ht with rfl|rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (he rfl)
    · rintro (rfl|rfl|rfl)
      · exact ⟨by intro he; have := congrArg (fun s : Labels => i ∈ s) he; simp at this,Or.inl (Or.inl rfl)⟩
      · exact ⟨by intro he; have := congrArg (fun s : Labels => j ∈ s) he; simp [hij.symm] at this,Or.inr ⟨∅,Or.inl rfl,rfl⟩⟩
      · exact ⟨by intro he; have := congrArg (fun s : Labels => i ∈ s) he; simp [hij] at this,Or.inl (Or.inr rfl)⟩
  have hi : ({i,j} : Labels) \ {i} = {j} := by ext; simp; grind
  have hj : ({i,j} : Labels) \ {j} = {i} := by ext; simp; grind
  rw [cumulant_eq,h]
  simp only [sum_insert (by simp : (∅ : Labels) ∉ ({ {i}, {j} } : Finset Labels)),
    sum_insert (by simp [hij] : ({i} : Labels) ∉ ({ {j} } : Finset Labels)), sum_singleton,
    sdiff_empty, hi, hj, cumulant_empty]
  ring

theorem abs_cumulant_le {B : ℝ} (hB : 0 ≤ B) {A : Labels}
    (ht : ∀ S ⊆ A, |m true S| ≤ B) (hf : ∀ S ⊆ A, |m false S| ≤ 1) :
    |cumulant m A| ≤ B * 2 ^ (A.card + 1)^2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hn : ((A.powerset.erase A).card : ℝ) ≤ 2 ^ A.card := by
      rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow, ← card_powerset]
      exact_mod_cast card_le_card (erase_subset _ _)
    have hd : (1:ℝ) ≤ 2^A.card * 2^(A.card^2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    rw [cumulant_eq]
    refine (abs_sub ..).trans (le_trans (b := B + 2 ^ A.card * (B * 2^(A.card^2)))
      (add_le_add (ht A (Subset.refl A)) ((abs_sum_le_sum_abs ..).trans ?_)) ?_)
    · refine (sum_le_sum (g := fun _ => B * 2^(A.card^2)) fun S hs => ?_).trans ?_
      · have hS : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp (mem_erase.mp hs).2,(mem_erase.mp hs).1⟩
        rw [abs_mul]
        have hk := ih S hS (fun U hu => ht U (hu.trans hS.1)) (fun U hu => hf U (hu.trans hS.1))
        refine (mul_le_mul hk (hf _ sdiff_subset) (abs_nonneg _) (by positivity)).trans ?_
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (card_lt_card hS) 2)) hB
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hn (by positivity)
    · have hpow : (2:ℝ)^(A.card + 1)^2 ≥ 2 * (2^A.card * 2^(A.card^2)) := by
        rw [← pow_add, ← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hB)
      nlinarith only [mul_le_mul_of_nonneg_left hd hB]

end
end SKSharp.Cavity
