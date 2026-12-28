module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open SKSharp.Low

private lemma offSum_list_split {α : Type} (u v e m : α → ℝ) :
    ∀ l : List α, (∀ a ∈ l, u a - v a = e a + m a) →
      (l.map u).sum - (l.map v).sum = (l.map e).sum + (l.map m).sum
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a (by simp)
    have ht := offSum_list_split u v e m t (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma offSum_abs_add_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, |f x + g x| ∂μ ≤ (∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ := by
  have h := integral_add hf.abs hg.abs
  calc ∫ x, |f x + g x| ∂μ ≤ ∫ x, (|f x| + |g x|) ∂μ :=
        integral_mono (hf.add hg).abs (hf.abs.add hg.abs) (fun x => abs_add_le _ _)
    _ = (∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ := h

private lemma offSum_list_abs_sum {μ : Measure ℝ} {α : Type} (h : α → ℝ → ℝ) :
    ∀ l : List α, (∀ a ∈ l, Integrable (h a) μ) →
      Integrable (fun x => (l.map fun a => h a x).sum) μ ∧
      ∫ x, |(l.map fun a => h a x).sum| ∂μ ≤ (l.map fun a => ∫ x, |h a x| ∂μ).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ha : Integrable (h a) μ := hl a (by simp)
    obtain ⟨ht1, ht2⟩ := offSum_list_abs_sum h t (fun b hb => hl b (by simp [hb]))
    have hs : Integrable (fun x => (((a :: t).map fun c => h c x)).sum) μ :=
      Integrable.add (f := fun x => h a x) (g := fun x => (t.map fun c => h c x).sum) ha ht1
    refine ⟨hs, ?_⟩
    calc ∫ x, |(((a :: t).map fun c => h c x)).sum| ∂μ
        ≤ ∫ x, (|h a x| + |(t.map fun c => h c x).sum|) ∂μ :=
          integral_mono hs.abs (ha.abs.add ht1.abs) (fun x => by
            simp only [List.map_cons, List.sum_cons]
            exact abs_add_le _ _)
      _ = (∫ x, |h a x| ∂μ) + ∫ x, |(t.map fun c => h c x).sum| ∂μ :=
          integral_add ha.abs ht1.abs
      _ ≤ _ := by
          simp only [List.map_cons, List.sum_cons]
          linarith

private lemma offSum_list_sum_le_len {α : Type} {f : α → ℝ} {c : ℝ} :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a (by simp)
    have ht := offSum_list_sum_le_len t (fun b hb => h b (by simp [hb]))
    have e : ((a :: t).length : ℝ) * c = (t.length : ℝ) * c + c := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    simp only [List.map_cons, List.sum_cons]
    rw [e]
    linarith

private lemma offSum_list_pair {μ : Measure ℝ} {α : Type} (l : List α) (E M : α → ℝ → ℝ)
    (c1 c2 : ℝ) (hE : ∀ a ∈ l, Integrable (E a) μ) (hM : ∀ a ∈ l, Integrable (M a) μ)
    (hEc : ∀ a ∈ l, ∫ x, |E a x| ∂μ ≤ c1) (hMc : ∀ a ∈ l, ∫ x, |M a x| ∂μ ≤ c2) :
    Integrable (fun x => (l.map fun a => E a x).sum + (l.map fun a => M a x).sum) μ ∧
      ∫ x, |(l.map fun a => E a x).sum + (l.map fun a => M a x).sum| ∂μ
        ≤ (l.length : ℝ) * (c1 + c2) := by
  obtain ⟨iE, bE⟩ := offSum_list_abs_sum E l hE
  obtain ⟨iM, bM⟩ := offSum_list_abs_sum M l hM
  refine ⟨iE.add iM, ?_⟩
  have sE := offSum_list_sum_le_len (f := fun a => ∫ x, |E a x| ∂μ) (c := c1) l hEc
  have sM := offSum_list_sum_le_len (f := fun a => ∫ x, |M a x| ∂μ) (c := c2) l hMc
  calc ∫ x, |(l.map fun a => E a x).sum + (l.map fun a => M a x).sum| ∂μ
      ≤ (∫ x, |(l.map fun a => E a x).sum| ∂μ) + ∫ x, |(l.map fun a => M a x).sum| ∂μ :=
        offSum_abs_add_le iE iM
    _ ≤ (l.map fun a => ∫ x, |E a x| ∂μ).sum + (l.map fun a => ∫ x, |M a x| ∂μ).sum :=
        add_le_add bE bM
    _ ≤ (l.length : ℝ) * c1 + (l.length : ℝ) * c2 := add_le_add sE sM
    _ = (l.length : ℝ) * (c1 + c2) := by ring

private lemma offSum_finset_abs_sum {μ : Measure ℝ} {ι : Type} (t : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ t, Integrable (F i) μ) :
    Integrable (fun x => ∑ i ∈ t, F i x) μ ∧
      ∫ x, |∑ i ∈ t, F i x| ∂μ ≤ ∑ i ∈ t, ∫ x, |F i x| ∂μ := by
  have hI := integrable_finsetSum t hF
  refine ⟨hI, ?_⟩
  calc ∫ x, |∑ i ∈ t, F i x| ∂μ ≤ ∫ x, ∑ i ∈ t, |F i x| ∂μ :=
        integral_mono hI.abs (integrable_finsetSum t (fun i hi => (hF i hi).abs))
          (fun x => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ t, ∫ x, |F i x| ∂μ := integral_finsetSum t (fun i hi => (hF i hi).abs)

private lemma offSum_pair {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ)
    (B : OffPanel X s i j) (k a b : ℕ) (hr : 0 ≤ X.r)
    (hlen : (B.list.length : ℝ) ≤ Sides.price s.length k)
    (hraw : ∀ e x, x ∈ X.region →
      X.offRaw s i j e x = (B.list.map fun R => B.read R (B.term R e) x).sum)
    (hbill : ∀ R ∈ B.list,
      (Integrable (B.error R) X.χ ∧
        (∫ x, |B.error R x| ∂X.χ) ≤ Sides.price s.length a * X.r ^ 3) ∧
      (Integrable (B.moving R) X.χ ∧
        (∫ x, |B.moving R x| ∂X.χ) ≤ Sides.price s.length b * X.r ^ 3)) :
    ∃ F : ℝ → ℝ, Integrable F X.χ ∧
      (∫ x, |F x| ∂X.χ) ≤ Sides.price s.length k *
        (Sides.price s.length a * X.r ^ 3 + Sides.price s.length b * X.r ^ 3) ∧
      ∀ x ∈ X.region, X.offRaw s i j true x - X.offRaw s i j false x = F x := by
  have hdiff : ∀ x ∈ X.region, X.offRaw s i j true x - X.offRaw s i j false x =
      (B.list.map fun R => B.error R x).sum + (B.list.map fun R => B.moving R x).sum := by
    intro x hx
    rw [hraw true x hx, hraw false x hx]
    refine offSum_list_split (fun R => B.read R (B.term R true) x)
      (fun R => B.read R (B.term R false) x) (fun R => B.error R x) (fun R => B.moving R x)
      B.list (fun R _ => ?_)
    simp only [OffPanel.error]
    ring
  obtain ⟨hI, hA⟩ := offSum_list_pair B.list (fun R => B.error R) (fun R => B.moving R)
    (Sides.price s.length a * X.r ^ 3) (Sides.price s.length b * X.r ^ 3)
    (fun R hR => (hbill R hR).1.1) (fun R hR => (hbill R hR).2.1)
    (fun R hR => (hbill R hR).1.2) (fun R hR => (hbill R hR).2.2)
  have hc0 : 0 ≤ Sides.price s.length a * X.r ^ 3 + Sides.price s.length b * X.r ^ 3 :=
    add_nonneg (mul_nonneg (Sides.price_pos _ _).le (pow_nonneg hr 3))
      (mul_nonneg (Sides.price_pos _ _).le (pow_nonneg hr 3))
  refine ⟨fun x => (B.list.map fun R => B.error R x).sum +
    (B.list.map fun R => B.moving R x).sum, hI, ?_, fun x hx => hdiff x hx⟩
  exact hA.trans (mul_le_mul_of_nonneg_right hlen hc0)

private lemma offSum_constant (N k a b d : ℕ) (α r : ℝ) (hα : α ^ 2 ≤ (2:ℝ) ^ N)
    (hr : 0 ≤ r) :
    α ^ 2 / 8 * (Sides.price d k * (Sides.price d a * r ^ 3 + Sides.price d b * r ^ 3)) ≤
      Sides.price d (N + k + a + b) * r ^ 3 := by
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  have hpk0 : 0 ≤ Sides.price d k := (Sides.price_pos d k).le
  have hpa : Sides.price d a ≤ (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hpb : Sides.price d b ≤ (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hW : (2:ℝ) ^ N ≤ (2:ℝ) ^ (N * (d + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
  have hprod : Sides.price d k * (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) =
      (2:ℝ) ^ ((k + a + b) * (d + 1) ^ 2) := by
    unfold Sides.price
    rw [← pow_add]
    congr 1
    ring
  have hC : Sides.price d (N + k + a + b) =
      (2:ℝ) ^ (N * (d + 1) ^ 2) * (2:ℝ) ^ ((k + a + b) * (d + 1) ^ 2) := by
    unfold Sides.price
    rw [← pow_add]
    congr 1
    ring
  have hsum : Sides.price d a * r ^ 3 + Sides.price d b * r ^ 3 ≤
      2 * (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hpa hr3, mul_le_mul_of_nonneg_right hpb hr3]
  have hstep1 : Sides.price d k * (Sides.price d a * r ^ 3 + Sides.price d b * r ^ 3) ≤
      Sides.price d k * (2 * (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) * r ^ 3) :=
    mul_le_mul_of_nonneg_left hsum hpk0
  have hnn : 0 ≤ Sides.price d k * (Sides.price d a * r ^ 3 + Sides.price d b * r ^ 3) :=
    mul_nonneg hpk0 (add_nonneg (mul_nonneg (Sides.price_pos d a).le hr3)
      (mul_nonneg (Sides.price_pos d b).le hr3))
  have hstep2 : α ^ 2 / 8 * (Sides.price d k * (Sides.price d a * r ^ 3 + Sides.price d b * r ^ 3)) ≤
      (2:ℝ) ^ N / 8 * (Sides.price d k * (2 * (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) * r ^ 3)) :=
    mul_le_mul (by linarith) hstep1 hnn (by positivity)
  have hfin : (2:ℝ) ^ N / 8 * (Sides.price d k * (2 * (2:ℝ) ^ ((a + b) * (d + 1) ^ 2) * r ^ 3)) =
      ((2:ℝ) ^ N * (2:ℝ) ^ ((k + a + b) * (d + 1) ^ 2)) * r ^ 3 / 4 := by
    rw [← hprod]
    ring
  have hWY : (2:ℝ) ^ N * (2:ℝ) ^ ((k + a + b) * (d + 1) ^ 2) ≤
      Sides.price d (N + k + a + b) := by
    rw [hC]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  have hr4 := mul_le_mul_of_nonneg_right hWY hr3
  have hnn2 : 0 ≤ ((2:ℝ) ^ N * (2:ℝ) ^ ((k + a + b) * (d + 1) ^ 2)) * r ^ 3 :=
    mul_nonneg (by positivity) hr3
  linarith

public theorem OffSum : SKSharp.Low.OffSumStatement := by
  intro _ P g k a b
  obtain ⟨N, hNlt⟩ := pow_unbounded_of_one_lt (P.β ^ 4) (by norm_num : (1:ℝ) < 2)
  refine ⟨N + k + a + b, ?_⟩
  intro X _ _ s _ h

  have hr : 0 ≤ X.r := by
    show 0 ≤ SKSharp.radius X.n
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

  have hβ' : X.D.β = P.β := X.hβ
  have hα : X.Q.alpha = X.D.β ^ 2 * (1 - X.D.ρ) * (((X.D.N : ℝ) - 1) / (X.D.N : ℝ)) := by
    have h1 : X.Q.alpha = SKUpper.incidentVariance X.D :=
      SKSharp.Heat.CompactRow.ofTrial_alpha X.D (n := X.n - 1) (by have := X.hn; omega)
        (by rw [X.hN]; have := X.hn; omega) X.ht X.hc
    rw [h1]
    unfold SKUpper.incidentVariance SKUpper.oldTime
    ring
  have hρ1 : 0 < X.D.ρ := X.ht.1
  have hρ2 : X.D.ρ < 1 := X.ht.2
  have hNr : (2:ℝ) ≤ (X.D.N : ℝ) := by
    rw [X.hN]
    exact_mod_cast X.hn
  have hu0 : 0 ≤ ((X.D.N : ℝ) - 1) / (X.D.N : ℝ) :=
    div_nonneg (by linarith) (by linarith)
  have hu1 : ((X.D.N : ℝ) - 1) / (X.D.N : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have ht0 : 0 ≤ 1 - X.D.ρ := by linarith
  have hα0 : 0 ≤ X.Q.alpha := by
    rw [hα]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) ht0) hu0
  have hαle : X.Q.alpha ≤ P.β ^ 2 := by
    rw [hα, hβ']
    have h2 : P.β ^ 2 * (1 - X.D.ρ) ≤ P.β ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg P.β) hρ1.le]
    calc P.β ^ 2 * (1 - X.D.ρ) * (((X.D.N : ℝ) - 1) / (X.D.N : ℝ))
        ≤ P.β ^ 2 * (1 - X.D.ρ) := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ht0) hu1
      _ ≤ P.β ^ 2 := h2
  have hα2 : X.Q.alpha ^ 2 ≤ (2:ℝ) ^ N := by
    calc X.Q.alpha ^ 2 ≤ (P.β ^ 2) ^ 2 := pow_le_pow_left₀ hα0 hαle 2
      _ = P.β ^ 4 := by ring
      _ ≤ (2:ℝ) ^ N := hNlt.le

  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = Sides.price s.length k *
      (Sides.price s.length a * X.r ^ 3 + Sides.price s.length b * X.r ^ 3) := ⟨_, rfl⟩
  have key : ∀ A : Finset ℕ, ∃ F : ℝ → ℝ, A.card = 2 → (Integrable F X.χ ∧
      (∫ x, |F x| ∂X.χ) ≤ K0 ∧ ∀ x ∈ X.region,
        X.offRaw s (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) true x -
          X.offRaw s (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) false x = F x) := by
    intro A
    by_cases hA : A.card = 2
    · have hne := (SKSharp.Heat.Sites.combMark_pair hA).1
      obtain ⟨B, hB1, hB2, hB3⟩ := h _ _ hne
      obtain ⟨F, hF⟩ := offSum_pair X s _ _ B k a b hr hB1 hB2 hB3
      exact ⟨F, fun _ => ⟨hF.1, by rw [hK0]; exact hF.2.1, hF.2.2⟩⟩
    · exact ⟨fun _ => 0, fun h2 => absurd h2 hA⟩
  choose F hF using key

  have hm6 : (Finset.range 4).card.choose 2 = 6 := by
    rw [Finset.card_range]
    rfl
  have hmcard : ((Finset.range 4).powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, hm6]

  have hslot : ∀ e x, X.slot (SKSharp.Low.row s) 3 e x =
      X.Q.alpha ^ 2 / 8 * SKSharp.Cavity.poolAverage (Finset.range 4) 2
        (fun A => X.offRaw s (SKSharp.Heat.Sites.combMark A)
          (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) e x) :=
    fun e x => rfl
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = X.Q.alpha ^ 2 / 8 *
      ((((Finset.range 4).card.choose 2 : ℕ) : ℝ))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, ∀ x, S x = ∑ A ∈ (Finset.range 4).powersetCard 2, F A x :=
    ⟨fun x => ∑ A ∈ (Finset.range 4).powersetCard 2, F A x, fun x => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ x, G x = c * S x := ⟨fun x => c * S x, fun x => rfl⟩
  have hsum_eq : ∀ x ∈ X.region, S x = ∑ A ∈ (Finset.range 4).powersetCard 2,
      (X.offRaw s (SKSharp.Heat.Sites.combMark A)
          (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) true x -
        X.offRaw s (SKSharp.Heat.Sites.combMark A)
          (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) false x) := by
    intro x hx
    rw [hS]
    exact Finset.sum_congr rfl
      (fun A hA => ((hF A (Finset.mem_powersetCard.mp hA).2).2.2 x hx).symm)
  have hint_sum := offSum_finset_abs_sum ((Finset.range 4).powersetCard 2) F
    (fun A hA => (hF A (Finset.mem_powersetCard.mp hA).2).1)
  have hSfun : S = fun x => ∑ A ∈ (Finset.range 4).powersetCard 2, F A x := funext hS
  have hSI : Integrable S X.χ := by
    rw [hSfun]
    exact hint_sum.1
  have hSb : ∫ x, |S x| ∂X.χ ≤ 6 * K0 := by
    rw [hSfun]
    calc ∫ x, |∑ A ∈ (Finset.range 4).powersetCard 2, F A x| ∂X.χ
        ≤ ∑ A ∈ (Finset.range 4).powersetCard 2, ∫ x, |F A x| ∂X.χ := hint_sum.2
      _ ≤ ∑ A ∈ (Finset.range 4).powersetCard 2, K0 :=
          Finset.sum_le_sum (fun A hA => (hF A (Finset.mem_powersetCard.mp hA).2).2.1)
      _ = 6 * K0 := by
          rw [Finset.sum_const, hmcard, nsmul_eq_mul]
          norm_num
  have hGI : Integrable G X.χ := by
    have hGfun : G = fun x => c * S x := funext hG
    rw [hGfun]
    exact hSI.const_mul c
  have hGabs : ∫ x, |G x| ∂X.χ ≤ c * (6 * K0) := by
    have hfun : (fun x => |G x|) = fun x => c * |S x| :=
      funext fun x => by rw [hG, abs_mul, abs_of_nonneg hc0]
    calc ∫ x, |G x| ∂X.χ = ∫ x, c * |S x| ∂X.χ := by rw [hfun]
      _ = c * ∫ x, |S x| ∂X.χ := integral_const_mul _ _
      _ ≤ c * (6 * K0) := mul_le_mul_of_nonneg_left hSb hc0

  have hinc : ∀ x ∈ X.region, X.slot (SKSharp.Low.row s) 3 true x -
      X.slot (SKSharp.Low.row s) 3 false x = G x := by
    intro x hx
    rw [hG, hsum_eq x hx, hslot, hslot, hc]
    simp only [SKSharp.Cavity.poolAverage, Finset.sum_sub_distrib]
    ring
  have hm : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hm
  have hGae : G =ᵐ[X.χ] History.increment (X.slot (SKSharp.Low.row s) 3) := by
    filter_upwards [hae] with x hx
    exact (hinc x hx).symm
  unfold Bill
  refine ⟨hGI.congr hGae, ?_⟩
  have hint : ∫ x, |History.increment (X.slot (SKSharp.Low.row s) 3) x| ∂X.χ
      = ∫ x, |G x| ∂X.χ :=
    integral_congr_ae (hGae.symm.mono fun x hx => by simp only [hx])
  rw [hint]
  refine hGabs.trans ?_
  have hcK : c * (6 * K0) = X.Q.alpha ^ 2 / 8 * K0 := by
    rw [hc, hm6]
    push_cast
    ring
  rw [hcK, hK0]
  exact offSum_constant N k a b s.length X.Q.alpha X.r hα2 hr

end SKSharp.Lower.Proofs
