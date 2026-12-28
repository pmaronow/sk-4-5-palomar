module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private lemma combMark_le_of_mem {A : Finset ℕ} {l : ℕ} (hl : l ∈ A) : combMark A ≤ l := by
  have hA0 : A.Nonempty := ⟨l, hl⟩
  simp only [combMark, hA0, dite_true]
  exact Finset.min'_le _ _ hl

private lemma combMark_erase_lt {A : Finset ℕ} (hA : A.card = 2) :
    combMark A < combMark (A.erase (combMark A)) := by
  have hi : combMark A ∈ A := combMark_mem (Finset.card_pos.mp (by omega))
  have hne' : (A.erase (combMark A)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hA]; norm_num)
  have hl : combMark (A.erase (combMark A)) ∈ A :=
    Finset.mem_of_mem_erase (combMark_mem hne')
  exact lt_of_le_of_ne (combMark_le_of_mem hl) (combMark_pair hA).1

private lemma pool_congr_aux {K : Finset ℕ} {j : ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ A ∈ K.powersetCard j, f A = g A) : poolAverage K j f = poolAverage K j g := by
  unfold poolAverage
  rw [Finset.sum_congr rfl h]

private lemma pool_smul_aux (K : Finset ℕ) (j : ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    poolAverage K j (fun A => c * f A) = c * poolAverage K j f := by
  unfold poolAverage
  rw [← Finset.mul_sum]
  ring

private lemma pool_sub_aux (K : Finset ℕ) {j : ℕ} (hj : j ≤ K.card) (f : Finset ℕ → ℝ)
    (c : ℝ) : poolAverage K j (fun A => f A - c) = poolAverage K j f - c := by
  have hpos : (K.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  unfold poolAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    mul_sub]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

public theorem ShortTiePool : SKSharp.ShortTiePoolStatement := by
  unfold ShortTiePoolStatement
  intro hMO d T n hcore x hx hnamed G hG
  have hG' : IgnoresMovingPair (D := d.D) G (none,false) (none,true) := hG
  have hdet : ∀ f g : JointName (n+1) → Configuration d.D.N,
      (∀ s ∈ Finset.univ.filter (fun s : JointName (n+1) => s.1.isSome), f s = g s) →
        G f = G g := by
    intro f g hfg
    apply hG' f g
    intro o ho1 ho2
    apply hfg
    rcases o with ⟨_ | k, t⟩
    · cases t
      · exact absurd rfl ho1
      · exact absurd rfl ho2
    · simp
  choose K K' hK using fun (i l : ℕ) (hil : i ≠ l) =>
    hMO d.D d.m d.hm d.hN d.ht d.hc d.mass (JointName (n+1)) G (none,false) (none,true)
      (by simp) hG' (jointPast x.1) x.2 hnamed.2.2 hnamed.1 hnamed.2.1
      (Finset.univ.filter (fun s : JointName (n+1) => s.1.isSome)) hdet i l hil
  let R : Finset (JointName (n+1)) := Finset.univ.filter (fun s : JointName (n+1) => s.1.isSome)
  let E : ℕ → ℕ → ℝ := fun i l =>
    if h : i < l then
      jointMixedError d.D d.ht.1 G (none,false) (none,true) (jointPast x.1) x.2 R i l (K i l h.ne)
    else if h' : l < i then
      jointMixedError d.D d.ht.1 G (none,false) (none,true) (jointPast x.1) x.2 R i l
        (K' l i h'.ne)
    else 0
  have hE1 : ∀ i l : ℕ, ∀ h : i < l, E i l =
      jointMixedError d.D d.ht.1 G (none,false) (none,true) (jointPast x.1) x.2 R i l
        (K i l h.ne) :=
    fun i l h => by simp only [E, h, dite_true]
  have hE2 : ∀ i l : ℕ, ∀ h : l < i, E i l =
      jointMixedError d.D d.ht.1 G (none,false) (none,true) (jointPast x.1) x.2 R i l
        (K' l i h.ne) := by
    intro i l h
    have hn : ¬ i < l := not_lt.mpr h.le
    simp only [E, hn, h, dite_false, dite_true]
  let g : Finset ℕ → ℝ := fun A =>
    combGateResponse d.D d.ht.1 d.row (none,false) (none,true) G (jointTree x) x.2
        (combMark A) (combMark (A.erase (combMark A))) false true +
      combGateResponse d.D d.ht.1 d.row (none,false) (none,true) G (jointTree x) x.2
        (combMark A) (combMark (A.erase (combMark A))) true false
  let Ef : Finset ℕ → ℝ := fun A =>
    E (combMark A) (combMark (A.erase (combMark A))) +
      E (combMark (A.erase (combMark A))) (combMark A)
  have hA : ∀ A ∈ shortTiePool.powersetCard 2,
      d.row.alpha^2/8 * g A = blend d.D * T.mixed (n+1) (x,G) + d.row.alpha^2/8 * Ef A := by
    intro A hA'
    have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA').2
    have hlt := combMark_erase_lt hcard
    have hmo := (hK (combMark A) (combMark (A.erase (combMark A))) hlt.ne).2.2.2
    show d.row.alpha^2/8 * _ = blend d.D * T.mixed (n+1) (x,G) +
      d.row.alpha^2/8 * (E (combMark A) (combMark (A.erase (combMark A))) +
        E (combMark (A.erase (combMark A))) (combMark A))
    rw [hE1 _ _ hlt, hE2 _ _ hlt, hcore.mixedEq x hx G hG]
    exact hmo
  have h4 : T.terms (n+1) (x,G) 4 = d.row.alpha^2/8 * poolAverage shortTiePool 2 g := by
    rw [hcore.termsEq x hx G]
    rfl
  have hcardS : 2 ≤ shortTiePool.card := by
    unfold shortTiePool
    simp
  constructor
  · unfold ShortTieStrictError
    dsimp only
    refine ⟨E, ?_, ?_⟩
    · intro i l hil
      rcases lt_or_gt_of_ne hil with h | h
      · exact ⟨K i l hil, fun q => ((hK i l hil).1 q).1, hE1 i l h⟩
      · exact ⟨K' l i hil.symm, fun q => ((hK l i hil.symm).1 q).2, hE2 i l h⟩
    · unfold shortTieError
      rw [h4]
      show d.row.alpha^2/8 * poolAverage shortTiePool 2 g - blend d.D * T.mixed (n+1) (x,G) =
        d.row.alpha^2/8 * poolAverage shortTiePool 2 Ef
      have hsum1 : poolAverage shortTiePool 2 (fun A => d.row.alpha^2/8 * Ef A) =
          d.row.alpha^2/8 * poolAverage shortTiePool 2 Ef :=
        pool_smul_aux _ _ _ _
      have hsum2 : poolAverage shortTiePool 2 (fun A => d.row.alpha^2/8 * Ef A) =
          poolAverage shortTiePool 2
            (fun A => d.row.alpha^2/8 * g A - blend d.D * T.mixed (n+1) (x,G)) := by
        apply pool_congr_aux
        intro A hA'
        show d.row.alpha^2/8 * Ef A = d.row.alpha^2/8 * g A - blend d.D * T.mixed (n+1) (x,G)
        have := hA A hA'
        linarith
      have hsum3 : poolAverage shortTiePool 2
            (fun A => d.row.alpha^2/8 * g A - blend d.D * T.mixed (n+1) (x,G)) =
          poolAverage shortTiePool 2 (fun A => d.row.alpha^2/8 * g A) -
            blend d.D * T.mixed (n+1) (x,G) :=
        pool_sub_aux _ hcardS _ _
      have hsum4 : poolAverage shortTiePool 2 (fun A => d.row.alpha^2/8 * g A) =
          d.row.alpha^2/8 * poolAverage shortTiePool 2 g :=
        pool_smul_aux _ _ _ _
      linarith [hsum1, hsum2, hsum3, hsum4]
  · rw [hcore.mixedEq x hx G hG]
    exact (hK 0 1 (by decide)).2.1

end SKSharp.Short.Proofs
