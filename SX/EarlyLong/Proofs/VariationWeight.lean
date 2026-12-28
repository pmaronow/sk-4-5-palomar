module
public import SX.EarlyLong.Statements.Variation
public import PlacementWeight
public import PlacementComb
public import HeatCombPanel
public import RowTransfer
public import HeatMarkedNames
public import HeatRankLimit
public import SKUpper.Geometry.Reserves
public import SKUpper.Geometry.Extraction

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.EarlyLong.Proofs

private theorem evar_mono_le {α : Type*} [LinearOrder α] {f : α → ℝ} (S : Set α) {m M : ℝ}
    (hf : Monotone f) (hb : ∀ q, f q ∈ Icc m M) :
    eVariationOn f S ≤ ENNReal.ofReal (M - m) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le ?_
  rintro ⟨a, b⟩ ⟨ha, hb', -⟩
  dsimp only at ha hb' ⊢
  rw [(hf.monotoneOn S).eVariationOn_eq ha hb']
  exact ENNReal.ofReal_le_ofReal (by linarith [(hb b).2, (hb a).1])

private theorem evar_add_le {α : Type*} [LinearOrder α] (f g : α → ℝ) (S : Set α) :
    eVariationOn (fun q => f q + g q) S ≤ eVariationOn f S + eVariationOn g S := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, us⟩
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i)))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f S + eVariationOn g S :=
        add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

private theorem prod_bound {ι α : Type*} [LinearOrder α] (S : Set α) (g : ι → α → ℝ)
    (L : List ι) :
    (∀ i ∈ L, (∀ q, ‖g i q‖ₑ ≤ 12) ∧ eVariationOn (g i) S ≤ 12) →
    (∀ q, ‖(L.map fun i => g i q).prod‖ₑ ≤ 12 ^ L.length) ∧
      eVariationOn (fun q => (L.map fun i => g i q).prod) S ≤
        (L.length : ℝ≥0∞) * 12 ^ L.length := by
  induction L with
  | nil =>
    intro _
    have hc := evar_mono_le (f := fun _ : α => (1:ℝ)) S (m := 1) (M := 1) monotone_const
      (fun _ => ⟨le_rfl, le_rfl⟩)
    refine ⟨fun q => by simp, ?_⟩
    simpa using hc
  | cons i L ih =>
    intro h
    obtain ⟨ihA, ihB⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨hiA, hiB⟩ := h i (List.mem_cons_self ..)
    refine ⟨fun q => ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [enorm_mul, pow_succ']
      exact mul_le_mul' (hiA q) (ihA q)
    · simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine le_trans (eVariationOn_fun_mul_le (s := S) (fun x _ => hiA x)
        (fun x _ => ihA x)) ?_
      calc _ ≤ 12 * ((L.length : ℝ≥0∞) * 12 ^ L.length) + 12 ^ L.length * 12 :=
            add_le_add (mul_le_mul_of_nonneg_left ihB zero_le)
              (mul_le_mul_of_nonneg_left hiB zero_le)
        _ = ((L.length + 1 : ℕ) : ℝ≥0∞) * 12 ^ (L.length + 1) := by push_cast; ring

private theorem enorm_to_abs (x : ℝ) (hx : ‖x‖ₑ ≤ 12 ^ 4) : |x| ≤ 4 * 12 ^ 4 := by
  have h12 : (12 : ℝ≥0∞) ^ 4 = ENNReal.ofReal (12 ^ 4) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [Real.enorm_eq_ofReal_abs, h12] at hx
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hx
  linarith [abs_nonneg x]

private theorem join_abs_le {w : SKSharp.Heat.CompactWeights}
    (hL : ∀ x, w.left x ∈ Icc (0:ℝ) 1) (hR : ∀ x, w.right x ∈ Icc (0:ℝ) 1)
    {k : ℕ} (hk : k ≤ 11) (x : SKSharp.Heat.ClockLevel) :
    |w.left x - (k:ℝ) * w.right x| ≤ 12 := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hk11 : (k:ℝ) ≤ 11 := by exact_mod_cast hk
  have h1 : (k:ℝ) * w.right x ≤ k := mul_le_of_le_one_right hk0 (hR x).2
  have h2 : 0 ≤ (k:ℝ) * w.right x := mul_nonneg hk0 (hR x).1
  have h3 := hL x
  have h4 := hR x
  rw [Set.mem_Icc] at h3 h4
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

private theorem draw_bound {w : SKSharp.Heat.CompactWeights}
    (hL : ∀ x, w.left x ∈ Icc (0:ℝ) 1) (hR : ∀ x, w.right x ∈ Icc (0:ℝ) 1)
    (hLm : Monotone w.left) (hRm : Monotone w.right)
    (S : Set SKSharp.Heat.ClockLevel) (pv : SKSharp.Heat.ClockLevel)
    (τ : SKSharp.Heat.ClockLevel → SKSharp.Heat.Placement.Times)
    (hpv : ∀ q, τ q pv = q) (hoth : ∀ q q' p, p ≠ pv → τ q p = τ q' p)
    (d : SKSharp.Heat.Placement.Draw) (hd : d.degree ≤ 11) :
    (∀ q, ‖SKSharp.Heat.Placement.Draw.coeff w (τ q) d‖ₑ ≤ 12) ∧
      eVariationOn (fun q => SKSharp.Heat.Placement.Draw.coeff w (τ q) d) S ≤ 12 := by
  cases d with
  | stay =>
    refine ⟨fun q => ?_, ?_⟩
    · show ‖(1:ℝ)‖ₑ ≤ 12
      simp
    · have hc := evar_mono_le (f := fun _ : SKSharp.Heat.ClockLevel => (1:ℝ)) S (m := 1) (M := 1)
        monotone_const (fun _ => ⟨le_rfl, le_rfl⟩)
      exact hc.trans (by simp)
  | birth _ _ _ =>
    refine ⟨fun q => ?_, ?_⟩
    · show ‖(-1:ℝ)‖ₑ ≤ 12
      simp
    · have hc := evar_mono_le (f := fun _ : SKSharp.Heat.ClockLevel => (-1:ℝ)) S (m := -1)
        (M := -1) monotone_const (fun _ => ⟨le_rfl, le_rfl⟩)
      exact hc.trans (by simp)
  | join p k =>
    have hk : k ≤ 11 := hd
    by_cases hp : p = pv
    · have hfun : (fun q => w.left (τ q p) - (k:ℝ) * w.right (τ q p)) =
          fun q => w.left q - (k:ℝ) * w.right q := by
        funext q
        rw [hp, hpv]
      refine ⟨fun q => ?_, ?_⟩
      · show ‖w.left (τ q p) - (k:ℝ) * w.right (τ q p)‖ₑ ≤ 12
        rw [Real.enorm_eq_ofReal_abs]
        calc ENNReal.ofReal |w.left (τ q p) - (k:ℝ) * w.right (τ q p)| ≤ ENNReal.ofReal 12 :=
              ENNReal.ofReal_le_ofReal (join_abs_le hL hR hk _)
          _ = 12 := by norm_num
      · show eVariationOn (fun q => w.left (τ q p) - (k:ℝ) * w.right (τ q p)) S ≤ 12
        rw [hfun]
        have hfun2 : (fun q => w.left q - (k:ℝ) * w.right q) =
            fun q => w.left q + (-(k:ℝ)) * w.right q := by
          funext q
          ring
        rw [hfun2]
        have h1 : eVariationOn w.left S ≤ 1 :=
          (evar_mono_le S hLm (fun q => hL q)).trans (by simp)
        have hC : ‖-(k:ℝ)‖ₑ ≤ 11 := by
          rw [Real.enorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
          calc ENNReal.ofReal (k:ℝ) ≤ ENNReal.ofReal 11 :=
                ENNReal.ofReal_le_ofReal (by exact_mod_cast hk)
            _ = 11 := by norm_num
        have h2 : eVariationOn (fun q => (-(k:ℝ)) * w.right q) S ≤ 11 := by
          refine (eVariationOn_fun_mul_le (s := S) (f := fun _ => -(k:ℝ)) (g := w.right)
            (C := 11) (D := 1) (fun x _ => hC) (fun x _ => ?_)).trans ?_
          · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hR x).1]
            exact ENNReal.ofReal_le_one.mpr (hR x).2
          · have hR1 : eVariationOn w.right S ≤ 1 :=
              (evar_mono_le S hRm (fun q => hR q)).trans (by simp)
            have hc : eVariationOn (fun _ : SKSharp.Heat.ClockLevel => -(k:ℝ)) S ≤ 0 :=
              (evar_mono_le (f := fun _ : SKSharp.Heat.ClockLevel => -(k:ℝ)) S monotone_const
                (m := -(k:ℝ)) (M := -(k:ℝ)) (fun _ => ⟨le_rfl, le_rfl⟩)).trans (by simp)
            calc 11 * eVariationOn w.right S + 1 * eVariationOn (fun _ => -(k:ℝ)) S
                ≤ 11 * 1 + 1 * 0 :=
                  add_le_add (mul_le_mul_of_nonneg_left hR1 zero_le)
                    (mul_le_mul_of_nonneg_left hc zero_le)
              _ = 11 := by norm_num
        refine (evar_add_le _ _ S).trans ?_
        calc eVariationOn w.left S + eVariationOn (fun q => (-(k:ℝ)) * w.right q) S ≤ 1 + 11 :=
              add_le_add h1 h2
          _ = 12 := by norm_num
    · have hconst : ∀ q, τ q p = τ pv p := fun q => hoth q pv p hp
      have hfun : (fun q => w.left (τ q p) - (k:ℝ) * w.right (τ q p)) =
          fun _ : SKSharp.Heat.ClockLevel => w.left (τ pv p) - (k:ℝ) * w.right (τ pv p) := by
        funext q
        rw [hconst q]
      refine ⟨fun q => ?_, ?_⟩
      · show ‖w.left (τ q p) - (k:ℝ) * w.right (τ q p)‖ₑ ≤ 12
        rw [Real.enorm_eq_ofReal_abs]
        calc ENNReal.ofReal |w.left (τ q p) - (k:ℝ) * w.right (τ q p)| ≤ ENNReal.ofReal 12 :=
              ENNReal.ofReal_le_ofReal (join_abs_le hL hR hk _)
          _ = 12 := by norm_num
      · show eVariationOn (fun q => w.left (τ q p) - (k:ℝ) * w.right (τ q p)) S ≤ 12
        rw [hfun]
        exact (evar_mono_le (f := fun _ : SKSharp.Heat.ClockLevel =>
          w.left (τ pv p) - (k:ℝ) * w.right (τ pv p)) S monotone_const
          (m := w.left (τ pv p) - (k:ℝ) * w.right (τ pv p))
          (M := w.left (τ pv p) - (k:ℝ) * w.right (τ pv p))
          (fun _ => ⟨le_rfl, le_rfl⟩)).trans (by simp)

public theorem VariationWeight : SKSharp.EL.VariationWeightStatement := by
  unfold SKSharp.EL.VariationWeightStatement
  intro s r _ σ
  unfold SKSharp.EL.VBound
  have : IsFiniteMeasure (freeMeasure s.D) := ⟨freeMeasure_univ_lt_top s.D⟩
  have hmass : (freeMeasure s.D).real univ = 1 - s.D.s := freeMeasure_real_univ_reserve s.D
  have hs0 : (0:ℝ) ≤ s.D.s := s.D.floorRange.1.le
  have hL : ∀ x, (SKSharp.Heat.CompactWeights.ofFree s.D.s (freeMeasure s.D)).left x ∈
      Icc (0:ℝ) 1 := by
    intro x
    have h1 : (0:ℝ) ≤ (freeMeasure s.D).real (Iio x) := measureReal_nonneg
    have h2 : (freeMeasure s.D).real (Iio x) ≤ (freeMeasure s.D).real univ :=
      measureReal_mono (μ := freeMeasure s.D) (subset_univ _)
    rw [hmass] at h2
    show s.D.s + (freeMeasure s.D).real (Iio x) ∈ Icc (0:ℝ) 1
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hR : ∀ x, (SKSharp.Heat.CompactWeights.ofFree s.D.s (freeMeasure s.D)).right x ∈
      Icc (0:ℝ) 1 := by
    intro x
    have h1 : (0:ℝ) ≤ (freeMeasure s.D).real (Iic x) := measureReal_nonneg
    have h2 : (freeMeasure s.D).real (Iic x) ≤ (freeMeasure s.D).real univ :=
      measureReal_mono (μ := freeMeasure s.D) (subset_univ _)
    rw [hmass] at h2
    show s.D.s + (freeMeasure s.D).real (Iic x) ∈ Icc (0:ℝ) 1
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hLm : Monotone (SKSharp.Heat.CompactWeights.ofFree s.D.s (freeMeasure s.D)).left := by
    intro a b hab
    have h := measureReal_mono (μ := freeMeasure s.D) (Iio_subset_Iio hab)
    show s.D.s + (freeMeasure s.D).real (Iio a) ≤ s.D.s + (freeMeasure s.D).real (Iio b)
    linarith
  have hRm : Monotone (SKSharp.Heat.CompactWeights.ofFree s.D.s (freeMeasure s.D)).right := by
    intro a b hab
    have h := measureReal_mono (μ := freeMeasure s.D) (Iic_subset_Iic.mpr hab)
    show s.D.s + (freeMeasure s.D).real (Iic a) ≤ s.D.s + (freeMeasure s.D).real (Iic b)
    linarith
  have hpv : ∀ q, r.assignment σ q r.pivot = q := by
    intro q
    change SKSharp.Heat.Placement.patchTimes {0, r.pivot, 1} σ
      (Function.update id r.pivot q) r.pivot = q
    rw [SKSharp.Heat.Placement.patchTimes_of_mem _ _ _ (by simp)]
    simp
  have hoth : ∀ q q' p, p ≠ r.pivot → r.assignment σ q p = r.assignment σ q' p := by
    intro q q' p hp
    change SKSharp.Heat.Placement.patchTimes {0, r.pivot, 1} σ
      (Function.update id r.pivot q) p =
      SKSharp.Heat.Placement.patchTimes {0, r.pivot, 1} σ
        (Function.update id r.pivot q') p
    by_cases hm : p ∈ ({0, r.pivot, 1} : Finset SKSharp.Heat.ClockLevel)
    · rw [SKSharp.Heat.Placement.patchTimes_of_mem _ _ _ hm,
        SKSharp.Heat.Placement.patchTimes_of_mem _ _ _ hm]
      simp [Function.update_of_ne hp]
    · rw [SKSharp.Heat.Placement.patchTimes_of_nmem _ _ _ hm,
        SKSharp.Heat.Placement.patchTimes_of_nmem _ _ _ hm]
  have hmarks : r.marks.length = 4 := by
    have h := congrArg List.length r.template.tags_eq
    rw [List.length_map, SKSharp.Cavity.tags_len] at h
    · rw [Finset.card_pair r.diff] at h
      omega
    · intro i
      rfl
  have hT : (SKSharp.Heat.Sites.historyTree SKSharp.EL.vLeft SKSharp.EL.vRight r.pivot []).size
      = 3 := by
    simp [SKSharp.Heat.Sites.historyTree, SKSharp.Heat.Placement.comb_size]
  obtain ⟨-, hlenDraws, hdegAll⟩ := SKSharp.Heat.Placement.route_size r.valid
  have hlen : r.path.draws.length = 4 := hlenDraws.trans hmarks
  have hdeg : ∀ d ∈ r.path.draws, d.degree ≤ 11 := by
    intro d hd
    have h := hdegAll d hd
    rw [hT, hmarks] at h
    omega
  have hW : ∀ q, r.weight s σ q = (r.path.draws.map fun d =>
      SKSharp.Heat.Placement.Draw.coeff (SKSharp.Heat.CompactWeights.ofFree s.D.s
        (freeMeasure s.D)) (r.assignment σ q) d).prod := fun q => rfl
  have hWf : r.weight s σ = fun q => (r.path.draws.map fun d =>
      SKSharp.Heat.Placement.Draw.coeff (SKSharp.Heat.CompactWeights.ofFree s.D.s
        (freeMeasure s.D)) (r.assignment σ q) d).prod := funext hW
  obtain ⟨hA, hB⟩ := prod_bound (r.cell σ)
    (fun d q => SKSharp.Heat.Placement.Draw.coeff (SKSharp.Heat.CompactWeights.ofFree s.D.s
      (freeMeasure s.D)) (r.assignment σ q) d)
    r.path.draws
    (fun d hd => draw_bound hL hR hLm hRm (r.cell σ) r.pivot (fun q => r.assignment σ q)
      hpv hoth d (hdeg d hd))
  rw [hlen] at hA hB
  rw [hWf]
  refine ⟨fun q _ => ?_, ?_⟩
  · dsimp only
    exact enorm_to_abs _ (hA q)
  · have hEq : ENNReal.ofReal (4 * 12 ^ 4) = ((4:ℕ):ℝ≥0∞) * 12 ^ 4 := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    exact hB.trans_eq hEq.symm

end SKSharp.EarlyLong.Proofs
