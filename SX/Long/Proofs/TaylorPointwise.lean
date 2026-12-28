module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open SKSharp.Long.Taylor SKSharp.Heat.Placement SKSharp.Heat.Sites
open scoped Classical

private theorem prod_nonneg_one {α : Type} (g : α → ℝ) (hg : ∀ x, 1 ≤ g x) (M : List α) :
    0 ≤ (M.map g).prod := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  linarith [hg x]

private theorem prod_le_list {α : Type} [DecidableEq α] (g : α → ℝ) (hg : ∀ x, 1 ≤ g x)
    (M : List α) :
    ∀ t : Finset α, (∀ y ∈ t, y ∈ M) → ∏ y ∈ t, g y ≤ (M.map g).prod := by
  induction M with
  | nil =>
    intro t ht
    have h0 : t = ∅ := Finset.eq_empty_of_forall_notMem (fun y hy => by simpa using ht y hy)
    simp [h0]
  | cons x M ih =>
    intro t ht
    have hM0 := prod_nonneg_one g hg M
    rw [List.map_cons, List.prod_cons]
    by_cases hx : x ∈ t
    · rw [← Finset.mul_prod_erase t g hx]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hg x])
      apply ih
      intro y hy
      have hyt := Finset.mem_of_mem_erase hy
      have hyne := Finset.ne_of_mem_erase hy
      rcases List.mem_cons.mp (ht y hyt) with h | h
      · exact absurd h hyne
      · exact h
    · have h1 : ∏ y ∈ t, g y ≤ (M.map g).prod := by
        apply ih
        intro y hy
        rcases List.mem_cons.mp (ht y hy) with h | h
        · exact absurd (h ▸ hy) hx
        · exact h
      nlinarith [mul_nonneg (sub_nonneg.mpr (hg x)) hM0]

private theorem le_list_prod {α : Type} [DecidableEq α] (g : α → ℝ) (hg : ∀ x, 1 ≤ g x)
    (M : List α) (u : α) (hu : u ∈ M) : g u ≤ (M.map g).prod := by
  have h := prod_le_list g hg M {u} (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hu)
  simpa using h

private theorem rpow_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3:ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3:ℝ)) ^ 2 = x ^ (2/3:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem prod_cube_root {α : Type} (I : Finset ℕ) (hI : I.card = 3) (M : ℝ) (hM : 0 ≤ M)
    (ℓ : ℕ → α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∏ i ∈ I, (M * g (ℓ i)) ^ (1/3:ℝ) = M * ∏ i ∈ I, (g (ℓ i)) ^ (1/3:ℝ) := by
  rw [Finset.prod_congr rfl (fun i _ => Real.mul_rpow hM (hg (ℓ i))), Finset.prod_mul_distrib,
    Finset.prod_const, hI, rpow_third_cube hM]

private theorem ordinary_bound {α : Type} [DecidableEq α] (I : Finset ℕ) (hI : I.card = 3)
    (ℓ : ℕ → α) (p q : α) (A wt : α → ℝ) (Ls : List α)
    (hA : ∀ x, 0 ≤ A x) (hwA : ∀ x, 1 + A x ^ 2 ≤ wt x) (hw1 : ∀ x, 1 ≤ wt x)
    (hcov : ∀ i ∈ I, ℓ i = p ∨ ℓ i = q ∨ ℓ i ∈ Ls)
    (hfull : ∀ y ∈ Ls, ¬ ∀ i ∈ I, ℓ i = y) :
    ∏ i ∈ I, A (ℓ i) ≤ (1 + A p ^ 3 + A q ^ 3) * (Ls.map wt).prod := by
  obtain ⟨Am, hAm⟩ : ∃ Am : ℝ, Am = max (max 1 (A p)) (A q) := ⟨_, rfl⟩
  have hAm1 : 1 ≤ Am := by
    rw [hAm]; exact le_trans (le_max_left 1 (A p)) (le_max_left _ _)
  have hAp : A p ≤ Am := by
    rw [hAm]; exact le_trans (le_max_right 1 (A p)) (le_max_left _ _)
  have hAq : A q ≤ Am := by
    rw [hAm]; exact le_max_right _ _
  have hcase : Am = 1 ∨ Am = A p ∨ Am = A q := by
    rw [hAm]
    rcases max_choice (max 1 (A p)) (A q) with h | h <;> rw [h]
    · rcases max_choice 1 (A p) with h' | h' <;> rw [h'] <;> simp
    · simp
  have hAm3 : Am ^ 3 ≤ 1 + A p ^ 3 + A q ^ 3 := by
    have hp3 := pow_nonneg (hA p) 3
    have hq3 := pow_nonneg (hA q) 3
    rcases hcase with h | h | h <;> rw [h] <;> nlinarith
  have hsub : ∀ j ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).image ℓ, j ∈ Ls := by
    intro j hj
    obtain ⟨i0, hi0, hj0⟩ := Finset.mem_image.mp hj
    have hi0' := Finset.mem_filter.mp hi0
    rcases hcov i0 hi0'.1 with h | h | h
    · exact absurd (Or.inl h) hi0'.2
    · exact absurd (Or.inr h) hi0'.2
    · exact hj0 ▸ h
  have hfib : ∀ j ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).image ℓ,
      ∏ i ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).filter (fun i => ℓ i = j), A (ℓ i)
        ≤ wt j := by
    intro j hj
    have hjLs := hsub j hj
    have hk : (I.filter (fun i => ℓ i = j)).card ≤ 2 := by
      have h' : ∃ i ∈ I, ℓ i ≠ j := by
        by_contra hc
        exact hfull j hjLs (fun i hi => by
          by_contra hne
          exact hc ⟨i, hi, hne⟩)
      obtain ⟨i', hi', hne⟩ := h'
      have hss : I.filter (fun i => ℓ i = j) ⊂ I :=
        Finset.filter_ssubset.mpr ⟨i', hi', hne⟩
      have hlt := Finset.card_lt_card hss
      omega
    have hkN : ((I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).filter (fun i => ℓ i = j)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) hk
      intro i hi
      have hi2 := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi2.1).1, hi2.2⟩
    have hconst : ∏ i ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).filter (fun i => ℓ i = j),
        A (ℓ i) = A j ^ ((I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).filter (fun i => ℓ i = j)).card := by
      rw [Finset.prod_congr rfl (fun i hi => congrArg A (Finset.mem_filter.mp hi).2),
        Finset.prod_const]
    rw [hconst]
    have hpow : ∀ k : ℕ, k ≤ 2 → A j ^ k ≤ 1 + A j ^ 2 := by
      intro k hk2
      interval_cases k <;> nlinarith [sq_nonneg (A j - 1), hA j, pow_one (A j)]
    linarith [hpow _ hkN, hwA j]
  have hNb : ∏ i ∈ I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q)), A (ℓ i) ≤ (Ls.map wt).prod := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (s := I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q)))
      (t := (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).image ℓ) (g := ℓ)
      (fun i hi => Finset.mem_image_of_mem ℓ hi) (fun i => A (ℓ i))]
    have hstep : ∏ j ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).image ℓ,
          ∏ i ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).filter (fun i => ℓ i = j), A (ℓ i)
        ≤ ∏ j ∈ (I.filter (fun i => ¬ (ℓ i = p ∨ ℓ i = q))).image ℓ, wt j := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact Finset.prod_nonneg (fun i _ => hA _)
      · intro j hj
        exact hfib j hj
    exact le_trans hstep (prod_le_list wt hw1 Ls _ hsub)
  have hPb : ∏ i ∈ I.filter (fun i => ℓ i = p ∨ ℓ i = q), A (ℓ i) ≤ Am ^ 3 := by
    calc ∏ i ∈ I.filter (fun i => ℓ i = p ∨ ℓ i = q), A (ℓ i)
        ≤ ∏ i ∈ I.filter (fun i => ℓ i = p ∨ ℓ i = q), Am := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact hA _
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with h | h
            · rw [h]; exact hAp
            · rw [h]; exact hAq
      _ = Am ^ (I.filter (fun i => ℓ i = p ∨ ℓ i = q)).card := by rw [Finset.prod_const]
      _ ≤ Am ^ 3 := by
          apply pow_le_pow_right₀ hAm1
          have := Finset.card_filter_le I (fun i => ℓ i = p ∨ ℓ i = q)
          omega
  rw [← Finset.prod_filter_mul_prod_filter_not I (fun i => ℓ i = p ∨ ℓ i = q) (fun i => A (ℓ i))]
  exact le_trans (mul_le_mul hPb hNb (Finset.prod_nonneg fun i _ => hA _) (pow_nonneg (by linarith) 3))
    (mul_le_mul_of_nonneg_right hAm3 (prod_nonneg_one wt hw1 Ls))

private theorem gain_nonneg (d : Row) (x : Paper.Overlap) : 0 ≤ gain d x := by
  unfold gain
  exact add_nonneg (Paper.parisiCDF_nonneg _ _) (SKUpper.varianceMap d.D x).2.1

public theorem TaylorPointwise : SKSharp.Long.Taylor.PointwiseStatement := by
  intro d t ht hB hMo hC hP hW
  unfold Pointwise
  intro z hz I hI l hl r hr σ hσ
  have hMpos : 0 < d.M := hB.signs.1
  have hMne : d.M ≠ 0 := hMpos.ne'
  have hH : 0 < d.H := hB.signs.2.2.2.1
  have hm : ∀ x, 0 ≤ m d 3 x := fun x => ((hMo.bound 3).2 x).1
  have hgain : ∀ x, 0 ≤ gain d x := fun x => gain_nonneg d x
  have hA0 : ∀ x, 0 ≤ (d.M * m d 3 x) ^ (1/3:ℝ) :=
    fun x => Real.rpow_nonneg (mul_nonneg hMpos.le (hm x)) _
  have hwA : ∀ x, 1 + ((d.M * m d 3 x) ^ (1/3:ℝ)) ^ 2 ≤ weight d x := by
    intro x
    rw [rpow_third_sq (mul_nonneg hMpos.le (hm x))]
    unfold weight
    have h1 := mul_nonneg (mul_nonneg hMpos.le (hgain x)) (hm x)
    have h2 : 0 ≤ (d.M * m d 3 x) ^ (2/3:ℝ) := Real.rpow_nonneg (mul_nonneg hMpos.le (hm x)) _
    linarith
  have hw1 : ∀ x, 1 ≤ weight d x := hW.one
  have hB0 : 0 ≤ basicMass d 3 z := by
    unfold basicMass
    have := hm z.1
    have := hm z.2
    have : (0:ℝ) ≤ 1 / d.M := div_nonneg zero_le_one hMpos.le
    linarith
  have hBge : 1 / d.M ≤ basicMass d 3 z := by
    unfold basicMass
    have := hm z.1
    have := hm z.2
    linarith
  have hP0 : 0 ≤ (r.freeSlots.map (fun u => weight d (σ u))).prod :=
    prod_nonneg_one _ (fun u => hw1 _) _
  have ht0 : 0 ≤ t ^ 5 := pow_nonneg (by linarith) 5
  have hRHS0 : 0 ≤ t ^ 5 * (d.H * basicMass d 3 z) * (r.freeSlots.map (fun u => weight d (σ u))).prod :=
    mul_nonneg (mul_nonneg ht0 (mul_nonneg hH.le hB0)) hP0
  have h4 : (0:ℝ) ≤ t ^ 4 := pow_nonneg (by linarith) 4
  have h2t : 2 * t ^ 4 ≤ t ^ 5 := by
    nlinarith [mul_nonneg h4 (show (0:ℝ) ≤ t - 2 by linarith)]
  by_cases ha : r.allowed σ
  · have hcoef := hC z hz I hI l hl r hr σ hσ ha
    have hord := hσ.order ha
    have hph : ((∃ i ∈ I, shared (r.tree.retimeClocks σ) i) →
          productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ) = 0) ∧
        |productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ)|
          ≤ 2 * d.H * ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ) :=
      hP z hz I hI _ hord.1 hσ.labels
    have hpan : panel d z I r σ = coeff d I r σ *
        productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ) := by
      simp only [panel, coeff, Route.panel, endpointCubicTest, realized]
      rw [endpointProductMoment_ordered d.D d.ht.1 id (SKSharp.Long.Taylor.seed d z) I _ hord.1]
      simp only [productMoment, id_eq]
      ring
    rw [hpan, abs_mul]
    by_cases hsh : ∃ i ∈ I, shared (r.tree.retimeClocks σ) i
    · rw [hph.1 hsh, abs_zero, mul_zero]
      exact hRHS0
    · simp only [not_exists, not_and] at hsh
      have hcovAll : ∀ i ∈ I, markedLevel (r.tree.retimeClocks σ) i = z.1 ∨
          markedLevel (r.tree.retimeClocks σ) i = z.2 ∨
          ∃ u ∈ r.freeSlots, markedLevel (r.tree.retimeClocks σ) i = σ u :=
        fun i hi => hσ.split i hi (hsh i hi)
      by_cases hg : ∃ u ∈ r.freeSlots, ∀ i ∈ I, markedLevel (r.tree.retimeClocks σ) i = σ u
      ·
        obtain ⟨u, hu, hall⟩ := hg
        have hAC : AllCross (r.tree.retimeClocks σ) I (σ u) := fun i hi => ⟨hsh i hi, hall i hi⟩
        have hcg := hcoef.2 u hu hAC
        have hc : ∀ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
            = (m d 3 (σ u)) ^ (1/3:ℝ) := fun i hi => by rw [hall i hi]
        have hpc : ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
            = m d 3 (σ u) := by
          rw [Finset.prod_congr rfl hc, Finset.prod_const, hI]
          exact rpow_third_cube (hm _)
        have hFb : |productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ)|
            ≤ 2 * d.H * m d 3 (σ u) := by
          have := hph.2
          rw [hpc] at this
          exact this
        have hpan_bound := mul_le_mul hcg hFb (abs_nonneg _)
          (le_trans (abs_nonneg _) hcg)
        have hPu : weight d (σ u) ≤ (r.freeSlots.map (fun u => weight d (σ u))).prod :=
          le_list_prod (fun v => weight d (σ v)) (fun v => hw1 _) r.freeSlots u hu
        have hweight : d.M * gain d (σ u) * m d 3 (σ u) ≤ weight d (σ u) := by
          unfold weight
          have := Real.rpow_nonneg (mul_nonneg hMpos.le (hm (σ u))) (2/3:ℝ)
          linarith
        have hGB : gain d (σ u) * m d 3 (σ u) ≤
            basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod := by
          have h1 : d.M * (gain d (σ u) * m d 3 (σ u)) ≤
              (r.freeSlots.map (fun u => weight d (σ u))).prod := by
            nlinarith [hweight, hPu]
          have h2 : gain d (σ u) * m d 3 (σ u)
              = (1 / d.M) * (d.M * (gain d (σ u) * m d 3 (σ u))) := by
            rw [one_div, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
          rw [h2]
          calc (1 / d.M) * (d.M * (gain d (σ u) * m d 3 (σ u)))
              ≤ (1 / d.M) * (r.freeSlots.map (fun u => weight d (σ u))).prod :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hMpos.le)
            _ ≤ basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod :=
                mul_le_mul_of_nonneg_right hBge hP0
        calc |coeff d I r σ| * |productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ)|
            ≤ (t ^ 4 * gain d (σ u)) * (2 * d.H * m d 3 (σ u)) := hpan_bound
          _ = (2 * t ^ 4) * (d.H * (gain d (σ u) * m d 3 (σ u))) := by ring
          _ ≤ t ^ 5 * (d.H * (gain d (σ u) * m d 3 (σ u))) :=
              mul_le_mul_of_nonneg_right h2t (mul_nonneg hH.le (mul_nonneg (hgain _) (hm _)))
          _ ≤ t ^ 5 * (d.H * (basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGB hH.le) ht0
          _ = t ^ 5 * (d.H * basicMass d 3 z) * (r.freeSlots.map (fun u => weight d (σ u))).prod := by
              ring
      ·
        have hg' : ∀ u ∈ r.freeSlots, ∃ i ∈ I, markedLevel (r.tree.retimeClocks σ) i ≠ σ u :=
          fun u hu => by
            by_contra hc
            exact hg ⟨u, hu, fun i hi => by
              by_contra hne
              exact hc ⟨i, hi, hne⟩⟩
        have hcov : ∀ i ∈ I, markedLevel (r.tree.retimeClocks σ) i = z.1 ∨
            markedLevel (r.tree.retimeClocks σ) i = z.2 ∨
            markedLevel (r.tree.retimeClocks σ) i ∈ r.freeSlots.map σ := by
          intro i hi
          rcases hcovAll i hi with h | h | ⟨u, hu, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (List.mem_map.mpr ⟨u, hu, h.symm⟩))
        have hfull : ∀ y ∈ r.freeSlots.map σ,
            ¬ ∀ i ∈ I, markedLevel (r.tree.retimeClocks σ) i = y := by
          intro y hy hall
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          obtain ⟨i, hi, hne⟩ := hg' u hu
          exact hne (hall i hi)
        have hbnd : ∏ i ∈ I, (d.M * m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
            ≤ (1 + ((d.M * m d 3 z.1) ^ (1/3:ℝ)) ^ 3 + ((d.M * m d 3 z.2) ^ (1/3:ℝ)) ^ 3)
              * ((r.freeSlots.map σ).map (weight d)).prod :=
          ordinary_bound I hI (markedLevel (r.tree.retimeClocks σ)) z.1 z.2
            (fun x => (d.M * m d 3 x) ^ (1/3:ℝ)) (weight d) (r.freeSlots.map σ)
            hA0 hwA hw1 hcov hfull
        have hcr : ∏ i ∈ I, (d.M * m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
            = d.M * ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ) :=
          prod_cube_root I hI d.M hMpos.le _ (fun x => m d 3 x) (fun x => hm x)
        have hK : 1 + ((d.M * m d 3 z.1) ^ (1/3:ℝ)) ^ 3 + ((d.M * m d 3 z.2) ^ (1/3:ℝ)) ^ 3
            = d.M * basicMass d 3 z := by
          rw [rpow_third_cube (mul_nonneg hMpos.le (hm _)),
            rpow_third_cube (mul_nonneg hMpos.le (hm _))]
          unfold basicMass
          field_simp
        have hmap : ((r.freeSlots.map σ).map (weight d)).prod
            = (r.freeSlots.map (fun u => weight d (σ u))).prod := by
          rw [List.map_map]
          rfl
        rw [hcr, hK, hmap] at hbnd
        have hcprod : ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
            ≤ basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod := by
          have h' : d.M * ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)
              ≤ d.M * (basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod) := by
            rw [← mul_assoc]
            exact hbnd
          exact le_of_mul_le_mul_left h' hMpos
        have hcoarse := mul_le_mul hcoef.1 hph.2 (abs_nonneg _) h4
        calc |coeff d I r σ| * |productMoment d.D d.ht.1 (SKSharp.Long.Taylor.seed d z) I (r.tree.retimeClocks σ)|
            ≤ t ^ 4 * (2 * d.H * ∏ i ∈ I, (m d 3 (markedLevel (r.tree.retimeClocks σ) i)) ^ (1/3:ℝ)) :=
              hcoarse
          _ ≤ t ^ 4 * (2 * d.H * (basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcprod (by linarith)) h4
          _ = (2 * t ^ 4) * (d.H * (basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod)) := by
              ring
          _ ≤ t ^ 5 * (d.H * (basicMass d 3 z * (r.freeSlots.map (fun u => weight d (σ u))).prod)) :=
              mul_le_mul_of_nonneg_right h2t (mul_nonneg hH.le (mul_nonneg hB0 hP0))
          _ = t ^ 5 * (d.H * basicMass d 3 z) * (r.freeSlots.map (fun u => weight d (σ u))).prod := by
              ring
  · have h0 : panel d z I r σ = 0 := by
      simp [panel, Route.panel, Route.factor_eq, ha]
    rw [h0, abs_zero]
    exact hRHS0

end SKSharp.Long.Proofs
