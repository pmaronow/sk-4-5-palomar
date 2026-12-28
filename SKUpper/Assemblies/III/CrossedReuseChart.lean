module
public import SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SKUpper

private theorem abs_integral_le_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f b : X → ℝ} (hb : Integrable b μ) (h : ∀ᵐ x ∂μ, |f x| ≤ b x) :
    |∫ x, f x ∂μ| ≤ ∫ x, b x ∂μ :=
  (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hb h)

private theorem oneDraw_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F c g : X → ℝ} {a b e V C G CG : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hiC : Integrable c μ) (hiG : Integrable g μ) (hiCG : Integrable (fun x => c x * g x) μ)
    (hm : μ.real univ ≤ V) (hc : (∫ x, c x ∂μ) ≤ V*C)
    (hg : (∫ x, g x ∂μ) ≤ V*G) (hcg : (∫ x, c x * g x ∂μ) ≤ V*CG)
    (h : ∀ᵐ x ∂μ, |F x| ≤ (a + c x) * (b + g x) + e) :
    |∫ x, F x ∂μ| ≤ V * ((a + C) * (b + G) + (e + CG)) := by
  let f₀ := (fun _ : X => a * b + e)
  let f₁ := (fun x => b * c x)
  let f₂ := (fun x => a * g x)
  let f₃ := (fun x => c x * g x)
  have h₀ : Integrable f₀ μ := integrable_const _
  have h₁ : Integrable f₁ μ := hiC.const_mul _
  have h₂ : Integrable f₂ μ := hiG.const_mul _
  have h' : ∀ᵐ x ∂μ, |F x| ≤ ((f₀ + f₁) + f₂ + f₃) x := by
    filter_upwards [h] with x hx
    apply hx.trans_eq
    simp only [f₀, f₁, f₂, f₃, Pi.add_apply]
    ring
  calc
    _ ≤ ∫ x, ((f₀ + f₁) + f₂ + f₃) x ∂μ := abs_integral_le_of_bound (((h₀.add h₁).add h₂).add hiCG) h'
    _ = μ.real univ * (a*b + e) + b * (∫ x, c x ∂μ) + a * (∫ x, g x ∂μ) + ∫ x, c x * g x ∂μ := by
      have hsum₃ := integral_add ((h₀.add h₁).add h₂) (show Integrable f₃ μ from hiCG)
      have hsum₂ := integral_add (h₀.add h₁) h₂
      have hsum₁ := integral_add h₀ h₁
      simp only [Pi.add_apply] at hsum₃ hsum₂ hsum₁ ⊢
      rw [hsum₃, hsum₂, hsum₁]
      simp only [f₀, f₁, f₂, f₃, integral_const_mul, integral_const, smul_eq_mul]
    _ ≤ V * (a*b + e) + b * (V*C) + a * (V*G) + V*CG := by gcongr
    _ ≤ _ := by
      have hV : 0 ≤ V := measureReal_nonneg.trans hm
      nlinarith only [mul_nonneg (mul_nonneg hV hC) hG]

def moveRankSum {v k : ℕ} (g : ℝ → ℝ) (u : WithinMove v k) : ℝ :=
  (u.creationRanks.map g).sum

theorem moveRankSum_nonneg {v k : ℕ} {g : ℝ → ℝ} (hg : ∀ w, 0 ≤ g w)
    (u : WithinMove v k) : 0 ≤ moveRankSum g u :=
  List.sum_nonneg (by simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    using fun x (_ : x ∈ u.creationRanks) => hg x)

private theorem moveRankSum_choice {v : ℕ} (f : ℝ → ℝ) (b : AddressChoice v) :
    ((choiceRanks b).map f).sum = rankPay f b := by
  cases b with
  | inl i => rfl
  | inr z => rcases z with ⟨i,w⟩; simp [choiceRanks, rankPay]

private theorem rankPay_mul {v : ℕ} (c g : ℝ → ℝ) (x : AddressChoice v) :
    rankPay (v := v) c x * rankPay g x = rankPay (fun r => c r * g r) x := by
  cases x with
  | inl i => simp [rankPay]
  | inr z => rcases z with ⟨i,w⟩; rfl

private theorem abs_withinMoveIntegral_rankSums {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (hk₆ : k ≤ 6) {c g : ℝ → ℝ} (hc : Measurable c) (hg : Measurable g)
    (hcn : ∀ r, 0 ≤ c r) (hgn : ∀ r, 0 ≤ g r)
    (hci : Integrable c (freeRanks D.s)) (hgi : Integrable g (freeRanks D.s))
    (hcgi : Integrable (fun r => c r * g r) (freeRanks D.s))
    {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (F : WithinMove H.vertices k → ℝ)
    (h : ∀ u, legalMove D H.skeleton u → |F u| ≤ (a + moveRankSum c u) * (b + moveRankSum g u) + e) :
    let C := ∫ r, c r ∂freeRanks D.s
    let G := ∫ r, g r ∂freeRanks D.s
    let CG := ∫ r, c r * g r ∂freeRanks D.s
    |withinMoveIntegral (D := D) H F| ≤ 160 * ((a + 2*C) * (b + 2*G) + (e + 2*CG)) := by
  intro C G CG
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let c' := rankPay (v := H.vertices) c
  let g' := rankPay (v := H.vertices) g
  have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk₆
  have hleg : ∀ᵐ x ∂ω, legalChoice D H.skeleton x := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have hm : ω.real univ ≤ 6 := (Marked.addressRankMeasure_real_univ_le D H.skeleton hk).trans hk'
  have hC : 0 ≤ C := integral_nonneg hcn
  have hG : 0 ≤ G := integral_nonneg hgn
  have hCG : 0 ≤ CG := integral_nonneg fun r => mul_nonneg (hcn r) (hgn r)
  obtain ⟨hc'i, hc'int⟩ := integral_rankPay_le D H.skeleton hc hci hcn
  obtain ⟨hg'i, hg'int⟩ := integral_rankPay_le D H.skeleton hg hgi hgn
  obtain ⟨hcg'i, hcg'int⟩ := integral_rankPay_le D H.skeleton (hc.mul hg) hcgi
    (fun r => mul_nonneg (hcn r) (hgn r))
  have hcg' : (fun x => c' x * g' x) = rankPay (fun r => c r * g r) := funext (rankPay_mul c g)
  have hc'n (x : AddressChoice H.vertices) : 0 ≤ c' x := by
    cases x with
    | inl i => exact le_rfl
    | inr z => exact hcn z.2
  have hg'n (x : AddressChoice H.vertices) : 0 ≤ g' x := by
    cases x with
    | inl i => exact le_rfl
    | inr z => exact hgn z.2
  have haInt {L : AddressChoice H.vertices → ℝ} {a' b' e' : ℝ}
      (ha' : 0 ≤ a') (hb' : 0 ≤ b') (he' : 0 ≤ e')
      (hL : ∀ᵐ x ∂ω, |L x| ≤ (a' + c' x) * (b' + g' x) + e') :
      |∫ x, L x ∂ω| ≤ 6 * ((a' + C) * (b' + G) + (e' + CG)) := by
    apply oneDraw_abs_le ha' hb' he' hC hG hc'i hg'i (hcg'.symm ▸ hcg'i) hm
      (hc'int.trans (mul_le_mul_of_nonneg_right hk' hC))
      (hg'int.trans (mul_le_mul_of_nonneg_right hk' hG)) _ hL
    rw [hcg']
    exact hcg'int.trans (mul_le_mul_of_nonneg_right hk' hCG)
  have hrInt {L : ℝ → ℝ} {s : Set ℝ} {a' b' e' : ℝ}
      (ha' : 0 ≤ a') (hb' : 0 ≤ b') (he' : 0 ≤ e')
      (hL : ∀ᵐ r ∂ν.restrict s, |L r| ≤ (a' + c r) * (b' + g r) + e') :
      |∫ r in s, L r ∂ν| ≤ (a' + C) * (b' + G) + (e' + CG) := by
    have hmass : (ν.restrict s).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ s)).trans (Marked.freeRanks_real_univ_le D)
    have hC' : (∫ r in s, c r ∂ν) ≤ 1*C := by
      rw [one_mul]
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hcn) hci
    have hG' : (∫ r in s, g r ∂ν) ≤ 1*G := by
      rw [one_mul]
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hgn) hgi
    have hCG' : (∫ r in s, c r * g r ∂ν) ≤ 1*CG := by
      rw [one_mul]
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun r => mul_nonneg (hcn r) (hgn r)) hcgi
    simpa only [one_mul] using oneDraw_abs_le ha' hb' he' hC hG hci.restrict hgi.restrict hcgi.restrict
      hmass hC' hG' hCG' hL
  let B := (a + 2*C) * (b + 2*G) + (e + 2*CG)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall : (a + C) * (b + G) + (e + CG) ≤ B := by
    dsimp only [B]
    gcongr <;> linarith
  have hsmaller : a*b + e ≤ B := by
    exact (show a*b + e ≤ (a + C) * (b + G) + (e + CG) by gcongr <;> linarith).trans hsmall
  have hold : |∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else
      if hij : i ≠ j then F (.oldPair i j hij) else 0| ≤ 36*B := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, (k : ℝ)*B := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        calc
          _ ≤ ∑ _ : Fin k, B := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hij : i = j
            · simp [hij, hB]
            · have hu := h (.oldPair i j hij) trivial
              simp only [moveRankSum, WithinMove.creationRanks, List.map_nil, List.sum_nil, add_zero] at hu
              rw [if_neg hij, dif_pos hij]
              exact hu.trans hsmaller
          _ = _ := by simp [nsmul_eq_mul]
      _ = (k : ℝ)*((k : ℝ)*B) := by simp [nsmul_eq_mul]
      _ ≤ 6 * (6 * B) := by gcongr
      _ = _ := by ring
  have holdFresh (i : Fin k) : |∫ x, F (.oldFresh i x) ∂ω| ≤ 6*B := by
    refine (haInt ha hb he ?_).trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
    filter_upwards [hleg] with x hx
    simpa only [moveRankSum, WithinMove.creationRanks, moveRankSum_choice] using h (.oldFresh i x) hx
  have hOne : |2 * ∑ i : Fin k, ∫ x, F (.oldFresh i x) ∂ω| ≤ 72*B := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => holdFresh i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    have hlin := mul_le_mul_of_nonneg_right hk' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB)
    linarith
  have hsame : |∫ x, cdf D (choiceAddress D H.skeleton x).2 * F (.same x) ∂ω| ≤ 6*B := by
    refine (haInt ha hb he ?_).trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
    filter_upwards [hleg] with x hx
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D (choiceAddress D H.skeleton x).2 from
      Paper.parisiCDF_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans ?_
    simpa only [moveRankSum, WithinMove.creationRanks, moveRankSum_choice] using h (.same x) hx
  have hsep : |∫ x, (∫ y, F (.separate x y) ∂ω) ∂ω| ≤ 36*B := by
    have hi (x : AddressChoice H.vertices) (hx : legalChoice D H.skeleton x) :=
      haInt (add_nonneg ha (hc'n x)) (add_nonneg hb (hg'n x)) he
        (L := fun y => F (.separate x y)) (by
          filter_upwards [hleg] with y hy
          simpa only [moveRankSum, WithinMove.creationRanks, List.map_append, List.sum_append,
            moveRankSum_choice, add_assoc] using h (.separate x y) ⟨hx,hy⟩)
    have houter : |∫ x, (∫ y, F (.separate x y) ∂ω) ∂ω| ≤ 6 * (6 * B) := by
      have houter := haInt (add_nonneg ha hC) (add_nonneg hb hG) (add_nonneg he hCG)
        (L := fun x => (∫ y, F (.separate x y) ∂ω) / 6) (by
          filter_upwards [hleg] with x hx
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
          convert hi x hx using 1 <;> ring)
      have hh : (∫ x, ((∫ y, F (.separate x y) ∂ω) / 6) ∂ω) =
          (∫ x, (∫ y, F (.separate x y) ∂ω) ∂ω) / 6 := integral_div _ _
      rw [hh, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at houter
      convert houter using 1 <;> dsimp only [B] <;> ring
    convert houter using 1 <;> ring
  have hbranch : |∫ x, (∫ r in {r | (choiceAddress D H.skeleton x).2 < freeQuantile D r},
      F (.branch x r) ∂ν) ∂ω| ≤ 6*B := by
    let s := fun x : AddressChoice H.vertices => {r | (choiceAddress D H.skeleton x).2 < freeQuantile D r}
    refine (haInt (add_nonneg ha hC) (add_nonneg hb hG) (add_nonneg he hCG)
      (L := fun x => ∫ r in s x, F (.branch x r) ∂ν) ?_).trans_eq ?_
    · filter_upwards [hleg] with x hx
      have hr : ∀ᵐ r ∂ν, r ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
      have hs : MeasurableSet (s x) :=
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi
      refine (hrInt (add_nonneg ha (hc'n x)) (add_nonneg hb (hg'n x)) he (s := s x) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_of_ae (s := s x) hr, ae_restrict_mem (μ := ν) hs] with r hr₀ hsr
        simpa only [moveRankSum, WithinMove.creationRanks, List.map_cons, List.map_append,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, moveRankSum_choice,
          add_assoc] using h (.branch x r) ⟨hx, hr₀, hsr⟩
      · ring
    · dsimp only [B]; ring
  have triangle (o f s m b : ℝ) : |o-f+s+m+b| ≤ |o|+|f|+|s|+|m|+|b| := by
    linarith only [abs_sub o f, abs_add_le (o-f) s, abs_add_le (o-f+s) m, abs_add_le (o-f+s+m) b]
  simp only [withinMoveIntegral, rankedSourceEvaluation, integral_zero, mul_zero, add_zero]
  exact (triangle _ _ _ _ _).trans (by linarith only [hold, hOne, hsep, hsame, hbranch, hB])

private theorem withinMoveIntegral_mul {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) (l : ℝ) :
    withinMoveIntegral (D := D) H (fun u => F u * l) = withinMoveIntegral (D := D) H F * l := by
  let old := fun i j : Fin k => if hij : i ≠ j then F (.oldPair i j hij) else 0
  have hOld (i j : Fin k) :
      (if i = j then 0 else if hij : i ≠ j then F (.oldPair i j hij) * l else 0) =
        (if i = j then 0 else old i j) * l := by
    by_cases hij : i = j <;> simp [hij, old]
  unfold withinMoveIntegral rankedSourceEvaluation
  simp only [hOld, old, integral_zero, mul_zero, add_zero,
    ← mul_assoc, integral_mul_const, ← Finset.sum_mul]
  ring

theorem connectedAppends_abs_le_rankSums {D : Trial} (A : ConnectedAppends D 4)
    {c g : ℝ → ℝ} (hc : Measurable c) (hg : Measurable g)
    (hcn : ∀ r, 0 ≤ c r) (hgn : ∀ r, 0 ≤ g r)
    (hci : Integrable c (freeRanks D.s)) (hgi : Integrable g (freeRanks D.s))
    (hcgi : Integrable (fun r => c r * g r) (freeRanks D.s))
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (h : ∀ u v, legalMove D A.base.skeleton u → legalMove D (u.apply A.first).after.skeleton v →
      |F u v| ≤ (moveRankSum c u + moveRankSum c v) * (moveRankSum g u + moveRankSum g v)) :
    |A.integral F| ≤ 409600 * ((∫ r, c r ∂freeRanks D.s) * (∫ r, g r ∂freeRanks D.s)) +
      102400 * (∫ r, c r * g r ∂freeRanks D.s) := by
  let C := ∫ r, c r ∂freeRanks D.s
  let G := ∫ r, g r ∂freeRanks D.s
  let CG := ∫ r, c r * g r ∂freeRanks D.s
  have hC : 0 ≤ C := integral_nonneg hcn
  have hG : 0 ≤ G := integral_nonneg hgn
  have hCG : 0 ≤ CG := integral_nonneg fun r => mul_nonneg (hcn r) (hgn r)
  let L := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after (F u)
  have hinner (u : A.FirstChoice) (hu : legalMove D A.base.skeleton u) :
      |L u| ≤ 160 * ((moveRankSum c u + 2*C) * (moveRankSum g u + 2*G) + 2*CG) := by
    have ha := Marked.addressedAppend_arity_bounds (u.apply A.first)
    apply (abs_withinMoveIntegral_rankSums (u.apply A.first).after (by omega) (by omega)
      hc hg hcn hgn hci hgi hcgi (e := 0) (moveRankSum_nonneg hcn u) (moveRankSum_nonneg hgn u)
      (by norm_num) (F u) (fun v hv => by simpa only [add_zero] using h u v hu hv)).trans_eq
    dsimp only [C,G,CG]
    ring
  have houter := abs_withinMoveIntegral_rankSums A.base (by norm_num) (by norm_num)
    hc hg hcn hgn hci hgi hcgi (a := 2*C) (b := 2*G) (e := 2*CG)
    (by positivity) (by positivity) (by positivity) (fun u => L u / 160) (fun u hu => by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 160), div_le_iff₀ (by norm_num : (0 : ℝ) < 160)]
      convert hinner u hu using 1
      ring)
  have hdiv : withinMoveIntegral (D := D) A.base (fun u => L u / 160) = A.integral F / 160 := by
    simp only [div_eq_mul_inv, withinMoveIntegral_mul, L, ConnectedAppends.integral]
  dsimp only at houter
  rw [hdiv, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 160), div_le_iff₀ (by norm_num : (0 : ℝ) < 160)] at houter
  convert houter using 1
  dsimp only [C,G,CG]
  ring

end SKUpper
