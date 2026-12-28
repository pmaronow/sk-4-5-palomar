module
public import SX.Long.Statements.ExteriorData
import HeatTwoCap
import HeatTwoPanelResidualPoint
import KNamedScalarCumulantMove
import PlacementWindow
import SitesPrices

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity LongTwig Scalar Moving
open Exterior
open scoped Classical

noncomputable section

private theorem slots_length (f : Panel) : f.slots.length = 4 := by
  have h := congrArg List.length (f.comb.tags_eq.trans f.order)
  simpa [marks] using h

private theorem base_size (f : Panel) : f.base.size = 6 := by
  simp [Panel.base, tree, history, comb_size]

private theorem labels_card (f : Panel) : ({f.i, f.j} : Labels).card = 2 :=
  Finset.card_pair f.ne

private theorem route_bounds (f : Panel) (r : Route X) (hr : r ∈ f.all) :
    r.tree.size ≤ 14 ∧ r.draws.length = 4 ∧ ∀ P ∈ r.draws, P.degree ≤ 14 := by
  have hr' : r ∈ routes 0 f.slots f.base := hr
  simpa only [base_size f, slots_length f] using route_size hr'

private theorem pivot_window (f : Panel) (r : Route X) (hr : r ∈ f.all) :
    r.tree.windowForks {f.pivot} = f.pivot ::ₘ 0 := by
  have hr' : r ∈ routes 0 f.slots f.base := hr
  have hBase : (f.base.windowForks univ).Nodup := by
    rw [Panel.base, tree, comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact f.comb.unique
  have hFresh : Unused 0 f.base f.slots := f.comb.fresh
  have hp : f.pivot ∈ f.base.forkNodes := history_pivot
  exact unique_slot (route_unique_clocks hFresh hr' hBase)
    ((route_has_slot hr' f.pivot).mpr (.inr hp))

private theorem slopeCap_le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (n m : ℕ) :
    scalarMovingSlopeCap x n m ≤ scalarMovingSlopeCap y n m := by
  have he : Real.exp (x ^ 2) ≤ Real.exp (y ^ 2) := Real.exp_le_exp.mpr h
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  gcongr

private theorem row_slope_cap (d : Row) {β : ℝ} (hβ : d.β = β) :
    scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ scalarMovingSlopeCap β 14 14 := by
  apply slopeCap_le_of_sq_le
  rw [Real.sq_sqrt d.Q.scalarRate_pos.le]
  have h := scalarRate_le d.Q
  change d.Q.scalarRate ≤ d.D.β ^ 2 at h
  rwa [d.hDB, hβ] at h

private def rectangleCap (S : ℝ) : ℝ :=
  4 * ((4 : ℝ) ^ 4 * (1 + 3 * (1 + ((14 : ℕ) : ℝ))) ^ 4) *
    cumulantRectangleCap (scalarArmRectangleCap (S * 3) (S * 3)) 2

private theorem rectangle_cap {n : ℕ} (Q : CompactRow n) {S : ℝ}
    (hS : scalarMovingSlopeCap (Real.sqrt Q.scalarRate) 14 14 ≤ S) :
    routePairCap Q 14 4 2 ≤ rectangleCap S := by
  let u := scalarMovingSlopeCap (Real.sqrt Q.scalarRate) 14 14 * 3
  have hu : 0 ≤ u := mul_nonneg (scalarMovingSlopeCap_nonneg _ _ _) (by norm_num)
  have hle : u ≤ S * 3 := mul_le_mul_of_nonneg_right hS (by norm_num)
  have harm : scalarArmRectangleCap u u ≤ scalarArmRectangleCap (S * 3) (S * 3) :=
    max_le_max le_rfl (max_le_max hle (max_le_max hle (mul_le_mul hle hle hu (hu.trans hle))))
  have hnonneg : 0 ≤ scalarArmRectangleCap u u :=
    zero_le_one.trans (one_le_scalarArmRectangleCap _ _)
  unfold routePairCap rectangleCap
  exact mul_le_mul_of_nonneg_left (cumulantRectangleCap_increasing 2 hnonneg harm)
    (by positivity)

private theorem floor_mass (D : Trial) : ‖D.s‖ + (freeMeasure D).real univ = 1 := by
  rw [Real.norm_of_nonneg D.floorRange.1.le]
  exact freeMass D

private theorem weights_bounded (D : Trial) :
    (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 ((freeMeasure D).real univ) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  simpa only [floor_mass D] using CompactWeights.ofFree_bounded D.s (freeMeasure D)

private theorem coefficient_cap (d : Row) (f : Panel) (r : Route X) (hr : r ∈ f.all)
    (σ : Times) : |coefficient d f r σ| ≤ (16 : ℝ) ^ 4 * 512 := by
  have hr' : r ∈ routes 0 f.slots f.base := hr
  have h := panelCoefficient_cap d.D d.Q Exterior.a Exterior.b {f.i, f.j} hr' σ
  dsimp only at h
  rw [floor_mass d.D] at h
  change |panelCoefficient d.D d.Q Exterior.a Exterior.b {f.i, f.j} r σ| ≤ _
  norm_num [base_size f, slots_length f, cumulantBound, labels_card f] at h ⊢
  exact h

private theorem multiplier_cap (D : Trial) (f : Panel) (r : Route X) (hr : r ∈ f.all)
    (σ : Times) : |r.multiplier (CompactWeights.ofFree D.s (freeMeasure D)) σ| ≤ (16 : ℝ) ^ 4 := by
  have hr' : r ∈ routes 0 f.slots f.base := hr
  have h := route_coeff_bound (weights_bounded D) hr' σ
  norm_num [Real.norm_eq_abs, base_size f, slots_length f] at h ⊢
  exact h

private theorem measure_increment (ν : Measure Level) [IsFiniteMeasure ν]
    {A B E : Set Level} (hAB : A ⊆ B) (hA : MeasurableSet A) (hE : B \ A ⊆ E) (s : ℝ) :
    |(s + ν.real B) - (s + ν.real A)| ≤ ν.real E := by
  rw [show (s + ν.real B) - (s + ν.real A) = ν.real B - ν.real A by ring,
    ← measureReal_sdiff hAB hA (measure_ne_top ν B),
    abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono hE (measure_ne_top ν E)

private theorem draw_change (D : Trial) (σ : Times) (u lo hi : Level) {H : ℝ}
    (hlo : lo ≤ σ u) (hhi : σ u ≤ hi) (hH : 0 ≤ H)
    (hmass : (freeMeasure D).real (Icc lo hi) ≤ H) (P : Draw) (hP : P.degree ≤ 14) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    |P.coeff w (Function.update σ u hi) - P.coeff w σ| ≤ 15 * H := by
  intro w
  cases P with
  | stay => simpa [Draw.coeff] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hH
  | birth v l p =>
      simpa [Draw.coeff] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hH
  | join p k =>
      by_cases hpu : p = u
      · subst p
        have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
        have hleft : |w.left hi - w.left (σ u)| ≤ H := by
          refine (measure_increment (freeMeasure D) (Iio_subset_Iio hhi)
            measurableSet_Iio ?_ D.s).trans hmass
          intro q hq
          exact ⟨hlo.trans (le_of_not_gt hq.2), (show q < hi from hq.1).le⟩
        have hright : |w.right hi - w.right (σ u)| ≤ H := by
          refine (measure_increment (freeMeasure D) (Iic_subset_Iic.mpr hhi)
            measurableSet_Iic ?_ D.s).trans hmass
          intro q hq
          exact ⟨hlo.trans (le_of_lt (lt_of_not_ge hq.2)), hq.1⟩
        have hk : (k : ℝ) ≤ 14 := by
          have hk' : k ≤ 14 := hP
          exact_mod_cast hk'
        simp only [Draw.coeff, Function.update_self]
        rw [show (w.left hi - (k : ℝ) * w.right hi) -
            (w.left (σ u) - (k : ℝ) * w.right (σ u)) =
            (w.left hi - w.left (σ u)) - (k : ℝ) * (w.right hi - w.right (σ u)) by ring]
        calc
          _ ≤ |w.left hi - w.left (σ u)| + (k : ℝ) * |w.right hi - w.right (σ u)| := by
            have hkabs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
            simpa only [← sub_eq_add_neg, abs_neg, abs_mul, hkabs] using
              abs_add_le (w.left hi - w.left (σ u)) (-((k : ℝ) * (w.right hi - w.right (σ u))))
          _ ≤ H + (k : ℝ) * H :=
            add_le_add hleft (mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg k))
          _ ≤ 15 * H := by linarith only [mul_le_mul_of_nonneg_right hk hH]
      · simpa [Draw.coeff, Function.update_of_ne hpu] using
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hH

private theorem abs_mul_sub_mul_le (a₁ b₁ a₀ b₀ : ℝ) :
    |a₁ * b₁ - a₀ * b₀| ≤ |a₁| * |b₁ - b₀| + |a₁ - a₀| * |b₀| := by
  rw [show a₁ * b₁ - a₀ * b₀ = a₁ * (b₁ - b₀) + (a₁ - a₀) * b₀ by ring]
  simpa only [abs_mul] using abs_add_le (a₁ * (b₁ - b₀)) ((a₁ - a₀) * b₀)

private theorem list_product_bounds {α : Type} (l : List α) (f g : α → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ i ∈ l, |f i| ≤ 16) (hg : ∀ i ∈ l, |g i| ≤ 16)
    (hd : ∀ i ∈ l, |f i - g i| ≤ δ) :
    |(l.map g).prod| ≤ (16 : ℝ) ^ l.length ∧
    |(l.map f).prod - (l.map g).prod| ≤ (l.length : ℝ) * 16 ^ l.length * δ := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [List.length_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      obtain ⟨hprod, hchange⟩ := ih
        (fun j hj => hf j (List.mem_cons_of_mem _ hj))
        (fun j hj => hg j (List.mem_cons_of_mem _ hj))
        (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      have hi : i ∈ i :: l := List.mem_cons_self
      constructor
      · rw [abs_mul, pow_succ']
        exact mul_le_mul (hg i hi) hprod (abs_nonneg _) (by norm_num)
      · calc
          _ ≤ |f i| * |(l.map f).prod - (l.map g).prod| +
              |f i - g i| * |(l.map g).prod| := abs_mul_sub_mul_le _ _ _ _
          _ ≤ 16 * ((l.length : ℝ) * 16 ^ l.length * δ) + δ * 16 ^ l.length :=
            add_le_add (mul_le_mul (hf i hi) hchange (abs_nonneg _) (by norm_num))
              (mul_le_mul (hd i hi) hprod (abs_nonneg _) hδ)
          _ ≤ 16 * ((l.length : ℝ) * 16 ^ l.length * δ) + 16 * (δ * 16 ^ l.length) :=
            add_le_add le_rfl (le_mul_of_one_le_left
              (show 0 ≤ δ * (16 : ℝ) ^ l.length by positivity) (by norm_num : (1 : ℝ) ≤ 16))
          _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

private theorem multiplier_change (D : Trial) (f : Panel) (r : Route X) (hr : r ∈ f.all)
    (σ : Times) (lo hi : Level) {H : ℝ} (hlo : lo ≤ σ f.pivot) (hhi : σ f.pivot ≤ hi)
    (hH : 0 ≤ H) (hmass : (freeMeasure D).real (Icc lo hi) ≤ H) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    |r.multiplier w (Function.update σ f.pivot hi) - r.multiplier w σ| ≤
      (60 * (16 : ℝ) ^ 4) * H := by
  intro w
  obtain ⟨_, hlen, hdegree⟩ := route_bounds f r hr
  have habs (τ : Times) (P : Draw) (hP : P ∈ r.draws) : |P.coeff w τ| ≤ 16 := by
    have h := P.coeff_norm (weights_bounded D) τ
    rw [Real.norm_eq_abs, mul_one] at h
    have hdeg : (P.degree : ℝ) ≤ 14 := by exact_mod_cast hdegree P hP
    exact h.trans (by linarith only [hdeg])
  have h := (list_product_bounds r.draws
    (Draw.coeff w (Function.update σ f.pivot hi)) (Draw.coeff w σ)
    (mul_nonneg (by norm_num) hH)
    (habs _) (habs _) (fun P hP => draw_change D σ f.pivot lo hi hlo hhi hH hmass P
      (hdegree P hP))).2
  rw [hlen] at h
  unfold Route.multiplier
  convert h using 1
  ring

private theorem clock_change (d : Row) {lo q hi : Level} (hlo : lo ≤ q) (hhi : q ≤ hi)
    (hvar : (varianceMap d.D hi : ℝ) - varianceMap d.D lo ≤ d.H) :
    |(d.Q.levelClock hi : ℝ) - d.Q.levelClock q| ≤ d.H := by
  have hclock : d.Q.levelClock = varianceMap d.D :=
    CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  rw [hclock]
  have hm := (CompactRow.trialVarianceClock_properties d.D d.hc).2.1.monotone
  have h₁ : (varianceMap d.D lo : ℝ) ≤ varianceMap d.D q := hm hlo
  have h₂ : (varianceMap d.D q : ℝ) ≤ varianceMap d.D hi := hm hhi
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact (sub_le_sub_left h₁ _).trans hvar

private theorem scalar_change (d : Row) (f : Panel) (r : Route X) (hr : r ∈ f.all)
    (σ : Times) (p : Level) {S : ℝ}
    (hS : scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ S)
    (hclock : |(d.Q.levelClock p : ℝ) - d.Q.levelClock (σ f.pivot)| ≤ d.H)
    (h₀ : StrictAt 0 (r.tree.retimeClocks σ))
    (h₁ : StrictAt 0 (r.tree.retimeClocks (Function.update σ f.pivot p))) :
    |scalarFactor d.Q d.D.profile.val (pair Exterior.a Exterior.b) {f.i, f.j}
        (r.tree.retimeClocks (Function.update σ f.pivot p)) -
      scalarFactor d.Q d.D.profile.val (pair Exterior.a Exterior.b) {f.i, f.j}
        (r.tree.retimeClocks σ)| ≤ cumulantMoveCap 2 * S * d.H := by
  have hr' : r ∈ routes 0 f.slots f.base := hr
  have hnames : r.tree.labels = (active ({f.i, f.j} : Labels)).val := f.comb.route_labels hr'
  have horder : Deletion.Ordered 0
      (r.tree.retimeClocks (Function.update σ f.pivot (σ f.pivot))) := by
    rw [Function.update_eq_self]
    exact Deletion.from_strict h₀.2
  have hab : Exterior.a ≠ Exterior.b := by decide
  have h := scalarFactor_symbolicSlot_lipschitz d.Q d.D.profile.val Exterior.a Exterior.b hab
    {f.i, f.j} r.tree σ f.pivot (σ f.pivot) p (pivot_window f r hr) hnames horder
    (Deletion.from_strict h₁.2)
  dsimp only at h
  rw [Function.update_eq_self, labels_card f] at h
  have hs := (route_bounds f r hr).1
  have hs' := (scalarMovingSlopeCap_mono (Real.sqrt d.Q.scalarRate) hs hs).trans hS
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hs' hclock (abs_nonneg _) ((scalarMovingSlopeCap_nonneg _ _ _).trans hS))
    (cumulantMoveCap_nonneg 2)

private def changeCap (S : ℝ) : ℝ :=
  (16 : ℝ) ^ 4 * (cumulantMoveCap 2 * S) + (60 * (16 : ℝ) ^ 4) * 512

private theorem coefficient_change (d : Row) (f : Panel) (r : Route X) (hr : r ∈ f.all)
    (z : LongList) (hz : Good d z) (σ : Times) (hlo : z.2 ≤ σ f.pivot) (hhi : σ f.pivot ≤ z.1)
    (h₀ : StrictAt 0 (r.tree.retimeClocks σ))
    (h₁ : StrictAt 0 (r.tree.retimeClocks (Function.update σ f.pivot z.1))) (hH : 0 ≤ d.H)
    {S : ℝ} (hS : scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ S) :
    |coefficient d f r (Function.update σ f.pivot z.1) - coefficient d f r σ| ≤
      changeCap S * d.H := by
  obtain ⟨_, _, _, _, _, _, hvar, _, hmass⟩ := hz
  let τ := Function.update σ f.pivot z.1
  let W := r.multiplier (CompactWeights.ofFree d.D.s (freeMeasure d.D))
  let G (v : Times) :=
    scalarFactor d.Q d.D.profile.val (pair Exterior.a Exterior.b) {f.i, f.j}
      (r.tree.retimeClocks v)
  change |W τ * G τ - W σ * G σ| ≤ _
  have hW : |W τ| ≤ (16 : ℝ) ^ 4 := multiplier_cap d.D f r hr τ
  have hG : |G σ| ≤ 512 := by
    have h := abs_scalarFactor d.Q d.D.profile.val (pair Exterior.a Exterior.b)
      (fun w => (pair_abs Exterior.a Exterior.b w).le) {f.i, f.j} (r.tree.retimeClocks σ)
    norm_num [cumulantBound, labels_card f] at h
    exact h
  have hW' : |W τ - W σ| ≤ (60 * (16 : ℝ) ^ 4) * d.H :=
    multiplier_change d.D f r hr σ z.2 z.1 hlo hhi hH hmass
  have hG' : |G τ - G σ| ≤ cumulantMoveCap 2 * S * d.H :=
    scalar_change d f r hr σ z.1 hS (clock_change d hlo hhi hvar) h₀ h₁
  calc
    _ ≤ |W τ| * |G τ - G σ| + |W τ - W σ| * |G σ| := abs_mul_sub_mul_le _ _ _ _
    _ ≤ (16 : ℝ) ^ 4 * (cumulantMoveCap 2 * S * d.H) + ((60 * (16 : ℝ) ^ 4) * d.H) * 512 :=
      add_le_add (mul_le_mul hW hG' (abs_nonneg _) (by positivity))
        (mul_le_mul hW' hG (abs_nonneg _) (by positivity))
    _ = _ := by unfold changeCap; ring

public theorem ExteriorCaps : SKSharp.Long.Exterior.CapsStatement := by
  unfold CapsStatement Across
  intro β _ K R _
  let S := scalarMovingSlopeCap β 14 14
  let C := max 1 (max S (max (rectangleCap S) (max ((16 : ℝ) ^ 4 * 512) (changeCap S))))
  refine ⟨C, 0, le_max_left _ _, le_rfl, Filter.Eventually.of_forall ?_⟩
  intro n d hβ _ _ _ t ht hscales
  have ht' : C ≤ t := by simpa only [Real.rpow_zero, mul_one] using ht
  have hs : scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ S := row_slope_cap d hβ
  have hS : S ≤ C := le_max_of_le_right (le_max_left _ _)
  have hR : rectangleCap S ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hU : (16 : ℝ) ^ 4 * 512 ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hL : changeCap S ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  refine ⟨hs.trans (hS.trans ht'), (rectangle_cap d.Q hs).trans (hR.trans ht'), ?_, ?_⟩
  · intro f r hr σ
    exact (coefficient_cap d f r hr σ).trans (hU.trans ht')
  · intro f r hr z hz σ hlo hhi h₀ h₁
    have hH : 0 ≤ d.H := hscales.pos.2.2.1.le
    exact (coefficient_change d f r hr z hz σ hlo hhi h₀ h₁ hH hs).trans
      (mul_le_mul_of_nonneg_right (hL.trans ht') hH)

end

end SKSharp.Long.Proofs
