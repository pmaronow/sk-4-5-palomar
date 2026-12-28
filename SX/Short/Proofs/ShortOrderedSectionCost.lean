module
public import SX.Short.Statements.OrderedDelay

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp SKSharp.Path SKSharp.Moving SKSharp.Delay SKSharp.Heat.MarkedNames
  SKSharp.Heat.Placement SKSharp.Cavity SKSharp.BudgetScale

private lemma ae_forall_list {T ι : Type*} [MeasurableSpace T] {μ : Measure T} (P : ι → T → Prop) :
    ∀ L : List ι, (∀ i ∈ L, ∀ᵐ z ∂μ, P i z) → ∀ᵐ z ∂μ, ∀ i ∈ L, P i z
  | [], _ => by simp
  | a :: L, h => by
    filter_upwards [h a (by simp), ae_forall_list P L (fun i hi => h i (by simp [hi]))]
      with z h1 h2
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact h1
    · exact h2 i hi'

private lemma list_sum_integral {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    (G : ι → T → ℝ) : ∀ L : List ι, (∀ i ∈ L, Integrable (G i) μ) →
    Integrable (fun z => (L.map (fun i => G i z)).sum) μ ∧
      ∫ z, (L.map (fun i => G i z)).sum ∂μ = (L.map (fun i => ∫ z, G i z ∂μ)).sum
  | [], _ => by simp
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := list_sum_integral G L (fun i hi => h i (by simp [hi]))
    have ha := h a (by simp)
    constructor
    · simp only [List.map_cons, List.sum_cons]
      exact ha.add h1
    · simp only [List.map_cons, List.sum_cons]
      rw [integral_add ha h1, h2]

private lemma list_integral_le {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    (G : ι → T → ℝ) (L : List ι) (hG : ∀ i ∈ L, Integrable (G i) μ) (A : ℝ)
    (hA : ∀ i ∈ L, ∫ z, G i z ∂μ ≤ A) :
    ∫ z, (L.map (fun i => G i z)).sum ∂μ ≤ L.length * A := by
  rw [(list_sum_integral G L hG).2]
  have h : ∀ x ∈ L.map (fun i => ∫ z, G i z ∂μ), x ≤ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hA i hi
  have := List.sum_le_length_nsmul _ A h
  simpa [nsmul_eq_mul] using this

private lemma le_list_sum_of_mem {ι : Type*} (f : ι → ℝ) :
    ∀ (L : List ι) (i : ι), (∀ j ∈ L, 0 ≤ f j) → i ∈ L → f i ≤ (L.map f).sum
  | [], _, _, hi => by simp at hi
  | a :: L, i, hnn, hi => by
    have hsum : 0 ≤ (L.map f).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hnn j (by simp [hj]))
    have ha : 0 ≤ f a := hnn a (by simp)
    rcases List.mem_cons.mp hi with rfl | hi'
    · simp only [List.map_cons, List.sum_cons]; linarith
    · have := le_list_sum_of_mem f L i (fun j hj => hnn j (by simp [hj])) hi'
      simp only [List.map_cons, List.sum_cons]; linarith

private lemma abs_integral_le_majorant {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    (F : T → ℝ) (G : ι → T → ℝ) (L : List ι) (A : ℝ)
    (hF : Integrable F μ) (hG : ∀ i ∈ L, Integrable (G i) μ) (hA : ∀ i ∈ L, ∫ z, G i z ∂μ ≤ A)
    (hnn : ∀ i ∈ L, ∀ᵐ z ∂μ, 0 ≤ G i z) (hF0 : ∀ᵐ z ∂μ, 0 ≤ F z)
    (hle : ∀ᵐ z ∂μ, ∃ i ∈ L, F z ≤ G i z) :
    ∫ z, |F z| ∂μ ≤ L.length * A := by
  refine le_trans ?_ (list_integral_le G L hG A hA)
  refine integral_mono_ae hF.abs (list_sum_integral G L hG).1 ?_
  filter_upwards [hF0, hle, ae_forall_list (fun i z => 0 ≤ G i z) L hnn] with z h0 hz hn
  obtain ⟨i, hi, hFi⟩ := hz
  rw [abs_of_nonneg h0]
  exact hFi.trans (le_list_sum_of_mem (fun j => G j z) L i hn hi)

private lemma split_bound {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
    {D} {b : Budget} {t : T → Level} {W r θ K R12 : ℝ} (hV : b.Valid D χ t) (hw : b.w = W)
    (hh : b.h = Real.sqrt r) (hj : b.j = 1) (hθ : 0 < θ)
    (hP : W ^ 2 * Moving.primary b θ ≤ K) (hS : W ^ 2 * Moving.secondary b θ ≤ R12)
    (q p : Level) :
    ∃ g : T → ℝ, Integrable g χ ∧ (∫ z, W ^ 2 * g z ∂χ) ≤ K * replicaVariance D q + 4 * R12 ∧
      ∀ᵐ z ∂χ, Delay.Covers (law D) (splitWeight D q) (oneLeaf D (t z) W 2)
        (history D ((t z : ℝ) - Real.sqrt r)) (history D ((t z : ℝ) + Real.sqrt r))
        (past D p) (g z) := by
  obtain ⟨g, hgi, hgp, hgc⟩ := hV.fixed_split hθ q p
  refine ⟨g, hgi, ?_, ?_⟩
  · rw [integral_const_mul]
    have h1 : W ^ 2 * (∫ z, g z ∂χ) ≤ W ^ 2 * b.price θ 4 (replicaVariance D q) :=
      mul_le_mul_of_nonneg_left hgp (sq_nonneg W)
    have h2 : W ^ 2 * b.price θ 4 (replicaVariance D q) =
        (W ^ 2 * Moving.primary b θ) * replicaVariance D q
          + 4 * (W ^ 2 * Moving.secondary b θ) := by
      unfold Budget.price Delay.bill Moving.primary Moving.secondary
      ring
    have h3 : (W ^ 2 * Moving.primary b θ) * replicaVariance D q ≤ K * replicaVariance D q :=
      mul_le_mul_of_nonneg_right hP (replicaVariance_nonneg D q)
    have h4 : 4 * (W ^ 2 * Moving.secondary b θ) ≤ 4 * R12 := by linarith
    linarith
  · filter_upwards [hgc] with z hz
    rw [hw, hh, hj] at hz
    exact hz

private lemma endpoint_split {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hD : d.Delayed k) (e : Bool) (q p : Level) :
    ∃ g : ShortOrderedZ → ℝ, Integrable g d.χ ∧
      (∫ z, d.x.W ^ 2 * g z ∂d.χ) ≤ (k:ℝ) ^ 3 * d.scale ^ 2 * replicaVariance d.D q + 4 * d.x.r ^ 12 ∧
      ∀ᵐ z ∂d.χ, Delay.Covers (law d.D) (splitWeight d.D q)
        (oneLeaf d.D (shortOrderedEnd e z) d.x.W 2)
        (history d.D ((shortOrderedEnd e z : ℝ) - Real.sqrt d.x.r))
        (history d.D ((shortOrderedEnd e z : ℝ) + Real.sqrt d.x.r)) (past d.D p) (g z) := by
  have hπ : IsFiniteMeasure d.π := d.pair.actual.finite
  have hfin : IsFiniteMeasure d.χ := isFiniteMeasure_of_le d.π d.pair.history.dominated
  obtain ⟨u, hu⟩ := hD e
  unfold ShortOrderedData.Valid at hu
  dsimp only at hu
  obtain ⟨hV, hw, hh, hj, hP1, hS1⟩ := hu
  have hn : 0 < n := by have := d.x.size; omega
  have hθ : 0 < threshold n := by
    unfold threshold
    exact Real.rpow_pos_of_pos (radius_pos hn) _
  exact split_bound hV hw hh hj hθ hP1 hS1 q p

private lemma rho_pos_of_delayed {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hD : d.Delayed k) : 0 < d.D.ρ := by
  have hπ : IsFiniteMeasure d.π := d.pair.actual.finite
  have hfin : IsFiniteMeasure d.χ := isFiniteMeasure_of_le d.π d.pair.history.dominated
  obtain ⟨u, hu⟩ := hD false
  unfold ShortOrderedData.Valid at hu
  dsimp only at hu
  exact hu.1.localEstimates.ht

private lemma freeSlots_length_le {a : ℕ} (ha : a ≤ 4) (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (hR : R ∈ c.panels) : R.freeSlots.length ≤ 8 := by
  have hm : ∀ (O : Type) (i : ℕ), (SKSharp.Heat.MarkedNames.marks (O := O) i).length = 2 :=
    fun _ _ => rfl
  have hcard : ∀ (O : Type) (A : Finset ℕ),
      (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := O)) A).length = 2 * A.card :=
    fun O A => SKSharp.Cavity.tags_len (hm O) A
  have h3 : (c.slots.map Prod.fst).length = 2 * a := by
    rw [c.panel.tags_eq, hcard, Finset.card_range]
  have h1 := (freeSlots_sub hR).length_le
  simp only [List.length_map] at h1 h3
  omega

public theorem ShortOrderedSectionCost : SKSharp.ShortOrderedSectionCostStatement := by
  intro s n d k hG hDel hP
  unfold ShortOrderedData.SectionCost
  intro a c R i j hdb b
  refine SKSharp.Heat.Placement.SlotsAE.mono _ _ (hP c R i j hdb b) ?_
  intro τ hτ
  dsimp only at hτ ⊢
  obtain ⟨hint, hpt⟩ := hτ
  obtain ⟨ha, hR, -⟩ := hdb
  have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
  have hlen8 := freeSlots_length_le ha4 c R hR
  have hk : (100000:ℝ) ≤ k := by exact_mod_cast hG.geom.large
  have hρ := rho_pos_of_delayed d k hDel
  set y := τ (R.tree.sharedLevel (mark j false) (mark j true)) with hy
  have hrm : replicaMoment d.D y 1 2 = replicaVariance d.D y := by
    unfold replicaMoment
    simp only [div_one, sq_abs]
    exact replica_centered_square d.D hρ y
  rw [hrm]
  have hsplit := fun (e : Bool) (q p : Level) => endpoint_split d k hDel e q p
  choose gg hgi hgb hgc using hsplit

  have hGint : ∀ t ∈ (0 :: R.freeSlots), Integrable
      (fun z => d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z) d.χ :=
    fun t _ => ((hgi false y (τ t)).const_mul _).add ((hgi true y (τ t)).const_mul _)
  have hAle : ∀ t ∈ (0 :: R.freeSlots),
      ∫ z, (d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z) ∂d.χ ≤
        2 * ((k:ℝ) ^ 3 * d.scale ^ 2 * replicaVariance d.D y + 4 * d.x.r ^ 12) := by
    intro t _
    rw [integral_add ((hgi false y (τ t)).const_mul _) ((hgi true y (τ t)).const_mul _)]
    linarith [hgb false y (τ t), hgb true y (τ t)]

  have hcov : ∀ᵐ z ∂d.χ, ∀ t ∈ (0 :: R.freeSlots), ∀ e : Bool,
      Delay.Covers (law d.D) (splitWeight d.D y) (oneLeaf d.D (shortOrderedEnd e z) d.x.W 2)
        (history d.D ((shortOrderedEnd e z : ℝ) - Real.sqrt d.x.r))
        (history d.D ((shortOrderedEnd e z : ℝ) + Real.sqrt d.x.r)) (past d.D (τ t))
        (gg e y (τ t) z) :=
    ae_forall_list _ _ (fun t _ => ae_all_iff.2 (fun e => hgc e y (τ t)))
  have hnn : ∀ t ∈ (0 :: R.freeSlots),
      ∀ᵐ z ∂d.χ, 0 ≤ d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z :=
    fun t ht => hcov.mono fun z hz =>
      add_nonneg (mul_nonneg (sq_nonneg _) (hz t ht false).nonneg)
        (mul_nonneg (sq_nonneg _) (hz t ht true).nonneg)

  have hmain : ∀ᵐ z ∂d.χ, 0 ≤ d.mixedSquare c R i j b τ z ∧
      ∃ t ∈ (0 :: R.freeSlots), d.mixedSquare c R i j b τ z ≤
        d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z := by
    filter_upwards [hpt, hcov] with z hz hcz
    have hG' : ∀ t ∈ (0 :: R.freeSlots),
        0 ≤ d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z := fun t ht =>
      add_nonneg (mul_nonneg (sq_nonneg _) (hcz t ht false).nonneg)
        (mul_nonneg (sq_nonneg _) (hcz t ht true).nonneg)
    rcases hz with h0 | ⟨e, t, ht, f, hproj, _, heq⟩
    · exact ⟨h0.ge, 0, by simp, h0.le.trans (hG' 0 (by simp))⟩
    · have hb := Moving.Projected.bounded hproj (Moving.oneLeaf_bounded d.D _ _ 2)
        (Filter.Eventually.of_forall fun ω => SKSharp.Path.oneLeaf_nonneg d.D _ _ 2 ω)
      have hmt : 0 ≤ Delay.markTest (law d.D) (splitWeight d.D y) f := by
        unfold Delay.markTest
        exact integral_nonneg_of_ae
          (hb.2.mono fun ω hω => mul_nonneg hω (SKSharp.Path.oneLeaf_nonneg d.D y 1 2 ω))
      have hcv : Delay.markTest (law d.D) (splitWeight d.D y) f ≤ gg e y (τ t) z :=
        Moving.Projected.covered hproj (hcz t ht e)
      refine ⟨by rw [heq]; exact mul_nonneg (sq_nonneg _) hmt, t, ht, ?_⟩
      rw [heq]
      have hWsq := sq_nonneg d.x.W
      have hF := mul_le_mul_of_nonneg_left hcv hWsq
      cases e
      · have hT := mul_nonneg hWsq (hcz t ht true).nonneg
        have hF' : d.x.W ^ 2 * Delay.markTest (law d.D) (splitWeight d.D y) f ≤
            d.x.W ^ 2 * gg false y (τ t) z := hF
        linarith
      · have hT := mul_nonneg hWsq (hcz t ht false).nonneg
        have hF' : d.x.W ^ 2 * Delay.markTest (law d.D) (splitWeight d.D y) f ≤
            d.x.W ^ 2 * gg true y (τ t) z := hF
        linarith
  have key := abs_integral_le_majorant (d.mixedSquare c R i j b τ)
    (fun t z => d.x.W ^ 2 * gg false y (τ t) z + d.x.W ^ 2 * gg true y (τ t) z)
    (0 :: R.freeSlots) (2 * ((k:ℝ) ^ 3 * d.scale ^ 2 * replicaVariance d.D y + 4 * d.x.r ^ 12))
    hint hGint hAle (fun t ht => hnn t ht) (hmain.mono fun z hz => hz.1)
    (hmain.mono fun z hz => hz.2)

  unfold ShortOrderedData.Cost
  refine ⟨hint, ?_⟩
  unfold UpperFlank.listAbs
  have hlenR : ((0 :: R.freeSlots).length : ℝ) ≤ 9 := by
    have : (0 :: R.freeSlots).length ≤ 9 := by simp only [List.length_cons]; omega
    exact_mod_cast this
  have hrv0 : 0 ≤ replicaVariance d.D y := replicaVariance_nonneg d.D y
  have hX : 0 ≤ d.scale ^ 2 * replicaVariance d.D y := mul_nonneg (sq_nonneg _) hrv0
  have hR12 : 0 ≤ d.x.r ^ 12 := Even.pow_nonneg (by decide) _
  have hA0 : 0 ≤ 2 * ((k:ℝ) ^ 3 * d.scale ^ 2 * replicaVariance d.D y + 4 * d.x.r ^ 12) := by
    have h3 : (0:ℝ) ≤ (k:ℝ) ^ 3 := by positivity
    have h4 : 0 ≤ (k:ℝ) ^ 3 * d.scale ^ 2 * replicaVariance d.D y :=
      mul_nonneg (mul_nonneg h3 (sq_nonneg _)) hrv0
    linarith
  have hk2 : (18:ℝ) ≤ (k:ℝ) ^ 2 := by
    have := (show (100000:ℝ) ^ 2 ≤ (k:ℝ) ^ 2 by gcongr)
    norm_num at this ⊢
    linarith
  have hk3 : (4:ℝ) ≤ (k:ℝ) ^ 3 := by
    have := (show (100000:ℝ) ^ 3 ≤ (k:ℝ) ^ 3 by gcongr)
    norm_num at this ⊢
    linarith
  have h3pos : (0:ℝ) ≤ (k:ℝ) ^ 3 := by positivity
  have h18 : 18 * (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hk2 h3pos]
  have h72 : (72:ℝ) ≤ (k:ℝ) ^ 5 := by linarith
  refine le_trans key (le_trans (mul_le_mul_of_nonneg_right hlenR hA0) ?_)
  nlinarith [mul_le_mul_of_nonneg_right h18 hX, mul_le_mul_of_nonneg_right h72 hR12]

end SKSharp.Short.Proofs
