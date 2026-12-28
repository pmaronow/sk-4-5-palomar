module
public import SX.Short.Statements.GrowthTransfer
public import ShortThermalPath

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames
open SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Thermal

noncomputable section

private lemma clip_contract (L x y : ℝ) :
    |SKUpper.clip L x - SKUpper.clip L y| ≤ |x-y| := by
  have h : LipschitzWith 1 (SKUpper.clip L) :=
    (LipschitzWith.id.const_min L).const_max (-L)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

private lemma clip_abs_le_bound {L x : ℝ} (hL : 0 ≤ L) :
    |SKUpper.clip L x| ≤ L := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clip_measurable (L : ℝ) : Measurable (SKUpper.clip L) := by
  have h : LipschitzWith 1 (SKUpper.clip L) :=
    (LipschitzWith.id.const_min L).const_max (-L)
  exact h.continuous.measurable

private lemma prod_abs_bound {ι : Type} (s : Finset ι)
    (u : ι → ℝ) (L : ℝ) (hu : ∀ i ∈ s, |u i| ≤ L) :
    |∏ i ∈ s, u i| ≤ L^s.card := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ s, |u i| ≤ ∏ _i ∈ s, L := by
        gcongr with i hi
        exact hu i hi
    _ = L^s.card := by simp [Finset.prod_const]

private lemma prod_diff_bound {ι : Type} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hu : ∀ i ∈ s, |u i| ≤ L) (hv : ∀ i ∈ s, |v i| ≤ L) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤
      L^s.card * ∑ i ∈ s, |u i-v i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hU := prod_abs_bound s u L (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      have hva := hv a (Finset.mem_insert_self a s)
      have hi := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => hv i (Finset.mem_insert_of_mem hi))
      have hL0 : 0 ≤ L := by linarith
      have hX : 0 ≤ ∑ i ∈ s, |u i-v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hpow0 : 0 ≤ L^s.card := pow_nonneg hL0 _
      have hpow : L^s.card ≤ L^(s.card+1) := pow_le_pow_right₀ hL (by omega)
      have hfactor : L*(L^s.card) = L^(s.card+1) := by rw [pow_succ]; ring
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha]
      have e : u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i) =
          (u a-v a)*(∏ i ∈ s, u i) + v a*((∏ i ∈ s, u i)-(∏ i ∈ s, v i)) := by ring
      rw [e]
      calc _ ≤ |(u a-v a)*(∏ i ∈ s, u i)| + |v a*((∏ i ∈ s, u i)-(∏ i ∈ s, v i))| :=
            abs_add_le _ _
        _ = (|u a-v a|)*|∏ i ∈ s, u i| + (|v a|)*|(∏ i ∈ s, u i)-(∏ i ∈ s, v i)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (|u a-v a|)*L^s.card + L*(L^s.card*∑ i ∈ s, |u i-v i|) := by
            gcongr
        _ ≤ (|u a-v a|)*L^(s.card+1) + L^(s.card+1)*∑ i ∈ s, |u i-v i| := by
            rw [← mul_assoc, hfactor]
            gcongr
        _ = L^(s.card+1)*((|u a-v a|)+∑ i ∈ s, |u i-v i|) := by ring

private lemma prod_diff_sq_bound {h : ℕ} (s : Finset (Fin h)) (L : ℝ)
    (hL : 1 ≤ L) (u v : Fin h → ℝ) (hu : ∀ i, |u i| ≤ L)
    (hv : ∀ i, |v i| ≤ L) :
    ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)^2 ≤
      (h:ℝ)*L^(2*h)*∑ i : Fin h, (u i-v i)^2 := by
  have hProd := prod_diff_bound s u v L hL (fun i _ => hu i) (fun i _ => hv i)
  have hCS := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |u i-v i|)
  have hcardNat : s.card ≤ h := by simpa using (Finset.card_le_univ s)
  have hcard : (s.card:ℝ) ≤ (h:ℝ) := by exact_mod_cast hcardNat
  have hsub : ∑ i ∈ s, |u i-v i|^2 ≤ ∑ i : Fin h, (u i-v i)^2 := by
    calc ∑ i ∈ s, |u i-v i|^2 = ∑ i ∈ s, (u i-v i)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sq_abs]
      _ ≤ ∑ i : Fin h, (u i-v i)^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun i _ _ => sq_nonneg (u i-v i))
  have hL0 : 0 ≤ L := by linarith
  have hsum0 : 0 ≤ ∑ i ∈ s, |u i-v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hProdSq :
      ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)^2 ≤
        (L^s.card * ∑ i ∈ s, |u i-v i|)^2 := by
    calc _ = |(∏ i ∈ s, u i) - ∏ i ∈ s, v i|^2 := (sq_abs _).symm
      _ ≤ (L^s.card * ∑ i ∈ s, |u i-v i|)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) hProd 2
  have hpow : (L^s.card)^2 ≤ L^(2*h) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hL (by omega)
  have hsum : (∑ i ∈ s, |u i-v i|)^2 ≤ (h:ℝ)*∑ i : Fin h, (u i-v i)^2 := by
    calc _ ≤ (s.card:ℝ)*∑ i ∈ s, |u i-v i|^2 := hCS
      _ ≤ (h:ℝ)*∑ i ∈ s, |u i-v i|^2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ (h:ℝ)*∑ i : Fin h, (u i-v i)^2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
  calc ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)^2
      ≤ (L^s.card)^2*(∑ i ∈ s, |u i-v i|)^2 := by rw [← mul_pow]; exact hProdSq
    _ ≤ L^(2*h)*((h:ℝ)*∑ i : Fin h, (u i-v i)^2) :=
        mul_le_mul hpow hsum (sq_nonneg _) (by positivity)
    _ = (h:ℝ)*L^(2*h)*∑ i : Fin h, (u i-v i)^2 := by ring

private lemma poly_diff_sq_bound {h : ℕ} (c : Fin (h+1) → ℝ)
    (S : Fin (h+1) → Finset (Fin h)) (u v δ : Fin h → ℝ) (L : ℝ)
    (hL : 1 ≤ L) (hu : ∀ i, |u i| ≤ L) (hv : ∀ i, |v i| ≤ L)
    (hLip : ∀ i, |u i-v i| ≤ |δ i|) :
    (∑ i, c i*((∏ j ∈ S i, u j)-(∏ j ∈ S i, v j)))^2 ≤
      ((h:ℝ)+1)*(∑ i, |c i|)^2 * ((h:ℝ)*L^(2*h)*∑ i, (δ i)^2) := by
  set d : Fin (h+1) → ℝ := fun i => (∏ j ∈ S i, u j)-(∏ j ∈ S i, v j) with hd_def
  set A : ℝ := ∑ i : Fin (h+1), |c i| with hA_def
  set K : ℝ := (h:ℝ)*L^(2*h)*∑ i : Fin h, (δ i)^2 with hK_def
  have hL0 : 0 ≤ L := by linarith
  have hK : 0 ≤ K := by positivity
  have hd : ∀ i : Fin (h+1), d i ^ 2 ≤ K := by
    intro i
    have hp := prod_diff_sq_bound (S i) L hL u v hu hv
    have hsum : ∑ j : Fin h, (u j-v j)^2 ≤ ∑ j : Fin h, (δ j)^2 :=
      Finset.sum_le_sum fun j _ => by
        have := pow_le_pow_left₀ (abs_nonneg (u j-v j)) (hLip j) 2
        simpa only [sq_abs] using this
    exact hp.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hCauchy := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin (h+1)))) (f := fun i => c i*d i)
  have hone : ∀ i : Fin (h+1), |c i| ≤ A := by
    intro i
    exact Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j))
      (Finset.mem_univ i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg (c j)
  have hcoeff : ∑ i : Fin (h+1), (c i)^2 ≤ A^2 := by
    calc ∑ i : Fin (h+1), (c i)^2 = ∑ i, (|c i|)*(|c i|) := by
          apply Finset.sum_congr rfl; intro i _; rw [← sq, sq_abs]
      _ ≤ ∑ i, (|c i|)*A := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hone i) (abs_nonneg _)
      _ = A^2 := by rw [← Finset.sum_mul, sq]
  have hsumprod : ∑ i : Fin (h+1), (c i*d i)^2 ≤ K*A^2 := by
    calc ∑ i : Fin (h+1), (c i*d i)^2 = ∑ i, (c i)^2*(d i)^2 := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i, (c i)^2*K := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
      _ = K*∑ i : Fin (h+1), (c i)^2 := by rw [← Finset.sum_mul]; ring
      _ ≤ K*A^2 := mul_le_mul_of_nonneg_left hcoeff hK
  have hcard : ((Finset.univ : Finset (Fin (h+1))).card : ℝ) = (h:ℝ)+1 := by
    simp
  rw [hcard] at hCauchy
  have : (∑ i, c i*((∏ j ∈ S i, u j)-(∏ j ∈ S i, v j))) = ∑ i, c i * d i := rfl
  rw [this]
  calc (∑ i, c i*d i)^2 ≤ ((h:ℝ)+1)*∑ i, (c i*d i)^2 := hCauchy
    _ ≤ ((h:ℝ)+1)*(K*A^2) := mul_le_mul_of_nonneg_left hsumprod (by positivity)
    _ = ((h:ℝ)+1)*A^2*K := by ring

private theorem fin_jensen {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Finite Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂μ := by
  have hi : Integrable f μ := Integrable.of_finite
  have hi2 : Integrable (fun z => (f z) ^ 2) μ := Integrable.of_finite
  have h0 : 0 ≤ ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ = (∫ z, (f z) ^ 2 ∂μ) - (∫ w, f w ∂μ) ^ 2 := by
    have he : (fun z => (f z - ∫ w, f w ∂μ) ^ 2) =
        fun z => ((f z) ^ 2 - (2 * ∫ w, f w ∂μ) * f z) + (∫ w, f w ∂μ) ^ 2 :=
      funext fun z => by ring
    have i1 : Integrable (fun z => (f z) ^ 2 - (2 * ∫ w, f w ∂μ) * f z) μ :=
      hi2.sub (hi.const_mul _)
    rw [he, integral_add i1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  linarith

private theorem point_bound {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite Y] (κ : Measure Y) [IsProbabilityMeasure κ] {h : ℕ}
    (P S : (Fin h → ℝ) → ℝ) (C : ℝ)
    (hS : ∀ a b, (S a - S b)^2 ≤ C * ∑ i, (a i - b i)^2)
    (a : Y → Fin h → ℝ) (b : Fin h → ℝ) :
    (∫ y, P (a y) ∂κ - P b)^2 ≤
      3*(∫ y, (P (a y) - S (a y))^2 ∂κ + C * ∑ i, ∫ y, (a y i - b i)^2 ∂κ +
        (P b - S b)^2) := by
  set x := ∫ y, (P (a y) - S (a y)) ∂κ with hx
  set m := ∫ y, (S (a y) - S b) ∂κ with hm
  have e : ∫ y, P (a y) ∂κ - P b = x + m + (S b - P b) := by
    rw [hx, hm, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have h1 : x^2 ≤ ∫ y, (P (a y) - S (a y))^2 ∂κ := fin_jensen κ _
  have h2 : m^2 ≤ C * ∑ i, ∫ y, (a y i - b i)^2 ∂κ := by
    refine (fin_jensen κ _).trans ?_
    calc ∫ y, (S (a y) - S b)^2 ∂κ ≤ ∫ y, C * ∑ i, (a y i - b i)^2 ∂κ :=
          integral_mono Integrable.of_finite Integrable.of_finite (fun y => hS _ _)
      _ = C * ∑ i, ∫ y, (a y i - b i)^2 ∂κ := by
          rw [integral_const_mul, integral_finsetSum _ (fun i _ => Integrable.of_finite)]
  rw [e]
  have h3 : (S b - P b)^2 = (P b - S b)^2 := by ring
  nlinarith [sq_nonneg (x-m), sq_nonneg (x-(S b - P b)), sq_nonneg (m-(S b - P b))]

private lemma nat_price (m j k : ℕ) (hk : 2*j+6 ≤ k) :
    3*(m+3)*(m+2)*(2^(j*(m+1)^2))^2 ≤ 2^(k*(m+1)^2) := by
  set n := m+1 with hn
  have hn1 : 1 ≤ n := by omega
  have hsq : n ≤ n^2 := by nlinarith
  have hlt : n^2 < 2^(n^2) := Nat.lt_two_pow_self
  have h1 : 3*(m+3)*(m+2) ≤ 2^5 * n^2 := by
    have : m+3 ≤ 3*n := by omega
    have : m+2 ≤ 2*n := by omega
    calc 3*(m+3)*(m+2) ≤ 3*(3*n)*(2*n) := by gcongr
      _ = 18*n^2 := by ring
      _ ≤ 2^5*n^2 := Nat.mul_le_mul_right (n^2) (by norm_num)
  have h2 : 2^5 * n^2 ≤ 2^(6*n^2) := by
    calc 2^5 * n^2 ≤ 2^5 * 2^(n^2) := Nat.mul_le_mul_left _ hlt.le
      _ = 2^(5+n^2) := by rw [pow_add]
      _ ≤ 2^(6*n^2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc 3*(m+3)*(m+2)*(2^(j*n^2))^2 ≤ 2^(6*n^2) * (2^(j*n^2))^2 := by gcongr; omega
    _ = 2^((2*j+6)*n^2) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2^(k*n^2) := Nat.pow_le_pow_right (by norm_num) (by gcongr)

private lemma real_price (m j k h : ℕ) (hh : h ≤ m+2) (hk : 2*j+6 ≤ k) (P : ℝ)
    (hP0 : 0 ≤ P) (hP : P ≤ Sides.price m j) :
    3*(((h:ℝ)+1)*P^2*(h:ℝ)) ≤ Sides.price m k := by
  have hn := nat_price m j k hk
  have hr : (3*((m:ℝ)+3)*((m:ℝ)+2)*((2:ℝ)^(j*(m+1)^2))^2) ≤ (2:ℝ)^(k*(m+1)^2) := by
    exact_mod_cast hn
  have hh' : (h:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hh
  have hP2 : P^2 ≤ ((2:ℝ)^(j*(m+1)^2))^2 := by
    unfold Sides.price at hP
    exact pow_le_pow_left₀ hP0 hP 2
  unfold Sides.price
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  calc 3*(((h:ℝ)+1)*P^2*(h:ℝ)) ≤ 3*(((m:ℝ)+3)*((2:ℝ)^(j*(m+1)^2))^2*((m:ℝ)+2)) := by
        have A1 : (h:ℝ)+1 ≤ (m:ℝ)+3 := by linarith
        have := mul_le_mul (mul_le_mul A1 hP2 (sq_nonneg _) (by positivity)) hh' h0
          (by positivity)
        linarith
    _ = 3*((m:ℝ)+3)*((m:ℝ)+2)*((2:ℝ)^(j*(m+1)^2))^2 := by ring
    _ ≤ _ := hr

private lemma slot_bound (D : Trial) (H W r : ℝ) (clipped : Bool) (q : Level) (u : ℝ)
    (hH : 0 < H) (hr : 0 < r) (hr1 : r ≤ 1) (hW : r ≤ W) (hu : |u| ≤ 4) :
    |SKSharp.shortGrowthSlot D H W clipped q u| ≤ 8/r := by
  have h8 : (2:ℝ) ≤ 8/r := by rw [le_div_iff₀ hr]; nlinarith
  have hWpos : 0 < W := lt_of_lt_of_le hr hW
  unfold SKSharp.shortGrowthSlot
  by_cases hc : clipped = true
  · simp only [hc, ↓reduceIte]
    have hm : |UpperFlank.clipMeanAt D H q| ≤ H :=
      SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D H
        (UpperFlank.pairClipAt_abs_le D hH.le q)
    have hcl : |SKUpper.clip H u| ≤ H := clip_abs_le_bound hH.le
    have hsub : |SKUpper.clip H u - UpperFlank.clipMeanAt D H q| ≤ 2*H := by
      rw [abs_le] at hcl hm ⊢
      constructor <;> linarith
    rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
    exact hsub.trans (mul_le_mul_of_nonneg_right h8 hH.le)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [abs_div, abs_of_pos hWpos, div_le_div_iff₀ hWpos hr]
    calc (|u|) * r ≤ 4*r := mul_le_mul_of_nonneg_right hu hr.le
      _ ≤ 8*W := by nlinarith [hW]

private lemma width_ge_radius (r A : ℝ) (hr : 0 < r) (hA : 1 ≤ A) :
    r ≤ UpperFlank.width r A := by
  unfold UpperFlank.width
  have h1 : (1:ℝ) ≤ A^(89/100:ℝ) := Real.one_le_rpow hA (by norm_num)
  nlinarith

private lemma charge_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N) :
    |w.charge z i t| ≤ 4 := by
  have hN : 0 < R.D.N := by rw [w.hN]; omega
  have ho0 := SpinGlass.Targets.abs_overlap_le_one hN (t (some i,false)) (t (some i,true))
  have ho : |overlap R.D.N (t (some i,false)) (t (some i,true))| ≤ 1 := ho0
  have hm := UpperFlank.mean_bounds R.D ((w.times z).1 i)
  unfold GrowthInput.charge
  rw [abs_le] at ho ⊢
  constructor <;> linarith [hm.1, hm.2, ho.1, ho.2]

private lemma oldSlot_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (hH : 0 < R.H)
    (hr : 0 < R.r) (hr1 : R.r ≤ 1) (hA : 1 ≤ R.A)
    (i : Fin w.h) (t : JointName w.h → Configuration R.D.N) :
    |w.oldSlot z i t| ≤ 8/R.r :=
  slot_bound R.D R.H R.W R.r (w.flag i) ((w.times z).1 i) (w.charge z i t)
    hH hr hr1 (width_ge_radius R.r R.A hr hA) (charge_bound w z i t)

private lemma newSlot_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (hH : 0 < R.H) (hr : 0 < R.r)
    (hr1 : R.r ≤ 1) (hA : 1 ≤ R.A) (i : Fin w.h) (t : Sample R.D) :
    |w.newSlot z i t| ≤ 8/R.r :=
  slot_bound R.D R.H R.W R.r (w.flag i) ((w.times z).1 i)
    (UpperFlank.rawPlanted R.D ((w.times z).1 i) t)
    hH hr hr1 (width_ge_radius R.r R.A hr hA) (UpperFlank.rawPlanted_bound R.D _ t)

private theorem rawPlanted_joint_lam (D : Trial) :
    Measurable (fun z : Level × Sample D => UpperFlank.rawPlanted D z.1 z.2) := by
  have h := UpperFlank.rawPlanted_joint D
  rw [Function.uncurry_def] at h
  exact h

private theorem slice_right {S : Type} [MeasurableSpace S] (Y : Level → S → ℝ)
    (hY : Measurable (fun z : Level × S => Y z.1 z.2)) (q : Level) :
    Measurable (Y q) :=
  hY.comp measurable_prodMk_left

private lemma newSlot_measurable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (i : Fin w.h) :
    Measurable (w.newSlot z i) := by
  have hr : Measurable (UpperFlank.rawPlanted R.D ((w.times z).1 i)) :=
    slice_right (UpperFlank.rawPlanted R.D) (rawPlanted_joint_lam R.D) _
  have hs : Measurable (w.slot z i) := by
    unfold GrowthInput.slot SKSharp.shortGrowthSlot
    by_cases h : w.flag i = true
    · simp only [h, ↓reduceIte]
      exact ((clip_measurable _).sub measurable_const).div_const _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact measurable_id.div_const _
  exact hs.comp hr

private lemma poly_measurable {X : Type} [MeasurableSpace X]
    {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) (z : p.T)
    (g : Fin w.h → X → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => w.poly z (fun i => g i x)) := by
  unfold GrowthInput.poly
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (Finset.measurable_prod _ (fun j _ => hg j)).const_mul _

private lemma poly_abs_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (v : Fin w.h → ℝ) (B : ℝ)
    (hB : 1 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    |w.poly z v| ≤ (∑ i, |w.coeff z i|)*B^w.h := by
  have hB0 : 0 ≤ B := by linarith
  have hterm : ∀ i : Fin (w.h+1),
      |w.coeff z i * ∏ j ∈ w.range i.val w.h, v j| ≤ (|w.coeff z i|) * B^w.h := by
    intro i
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (prod_abs_bound _ v B (fun j _ => hv j)).trans ?_
    refine pow_le_pow_right₀ hB ?_
    exact (Finset.card_le_univ _).trans (by simp)
  unfold GrowthInput.poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hterm i

private def errFull {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) : JointTest w.h R.D.N := fun t =>
  (w.poly z (fun i => w.oldSlot z i t) - w.screened z (fun i => w.oldSlot z i t))^2

private def errPlanted {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (s : Sample R.D) : ℝ :=
  (w.poly z (fun i => w.newSlot z i s) - w.screened z (fun i => w.newSlot z i s))^2

private lemma screened_lip {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (hL : 1 ≤ R.L) (a b : Fin w.h → ℝ) :
    (w.screened z a - w.screened z b)^2 ≤
      (((w.h:ℝ)+1)*(∑ i, |w.coeff z i|)^2*((w.h:ℝ)*R.L^(2*w.h))) * ∑ i, (a i - b i)^2 := by
  have hL0 : 0 ≤ R.L := by linarith
  have e : w.screened z a - w.screened z b = ∑ i, w.coeff z i *
      ((∏ j ∈ w.range i.val w.h, SKUpper.clip R.L (a j)) -
        ∏ j ∈ w.range i.val w.h, SKUpper.clip R.L (b j)) := by
    unfold GrowthInput.screened GrowthInput.poly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  have := poly_diff_sq_bound (w.coeff z) (fun i => w.range i.val w.h)
    (fun j => SKUpper.clip R.L (a j)) (fun j => SKUpper.clip R.L (b j)) (fun j => a j - b j)
    R.L hL (fun j => clip_abs_le_bound hL0) (fun j => clip_abs_le_bound hL0)
    (fun j => clip_contract _ _ _)
  refine this.trans (le_of_eq ?_)
  ring

private lemma loss_pointwise {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (C : ℝ)
    (hS : ∀ a b, (w.screened z a - w.screened z b)^2 ≤ C * ∑ i, (a i - b i)^2)
    (hfull : ∀ t, w.full z t = w.poly z (fun i => w.oldSlot z i t))
    (hpl : ∀ t, w.planted z t = w.poly z (fun i => w.newSlot z i t))
    (ω : Path.Point R.D) :
    w.loss z ω ≤ 3*(jointSideAverage R.D (w.times z) (errFull w z) ω +
      C * ∑ i, w.slotLoss z i ω + errPlanted w z ω) := by
  let S := comb (jointPast (w.times z).1)
  have := forestOutcomeSingleton (S := Configuration R.D.N) S.sideShape
  have := S.trialSideKernel_markov R.D
  have : IsProbabilityMeasure (S.trialSideKernel R.D ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel R.D) ω
  have key := point_bound (S.trialSideKernel R.D ω) (w.poly z) (w.screened z) C hS
    (fun y i => w.oldSlot z i (fun o => readSideName R.D S y (.inl o)))
    (fun i => w.newSlot z i ω)
  have e : w.loss z ω = (∫ y, w.poly z (fun i =>
      w.oldSlot z i (fun o => readSideName R.D S y (.inl o))) ∂S.trialSideKernel R.D ω -
      w.poly z (fun i => w.newSlot z i ω))^2 := by
    unfold GrowthInput.loss jointSideAverage
    rw [hpl ω]
    simp only [hfull]
    rfl
  rw [e]
  have e3 : errPlanted w z ω = (w.poly z (fun i => w.newSlot z i ω) -
      w.screened z (fun i => w.newSlot z i ω))^2 := rfl
  rw [e3]
  exact key

private theorem side_measurable (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) :
    Measurable (jointSideAverage D x G) := by
  have := forestOutcomeSingleton (S := Configuration D.N) (comb (jointPast x.1)).sideShape
  have := (comb (jointPast x.1)).trialSideKernel_markov D
  have he : jointSideAverage D x G = fun ω =>
      ∑ y, ((comb (jointPast x.1)).trialSideKernel D ω {y}).toReal *
        G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)) :=
    funext fun ω => by
      have : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
        IsMarkovKernel.isProbabilityMeasure (κ := (comb (jointPast x.1)).trialSideKernel D) ω
      exact integral_fintype Integrable.of_finite
  rw [he]
  refine Finset.measurable_sum _ fun y _ => ?_
  have hk : Measurable (fun ω : Path.Point D =>
      (comb (jointPast x.1)).trialSideKernel D ω {y}) :=
    (((comb (jointPast x.1)).trialSideKernel D).measurable_coe
      (measurableSet_singleton y)).comp (Path.measurable_sample D)
  exact hk.ennreal_toReal.mul_const _

private lemma errPlanted_measurable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) : Measurable (errPlanted w z) := by
  have h1 := poly_measurable w z _ (newSlot_measurable w z)
  have h2 := poly_measurable w z (fun i s => SKUpper.clip R.L (w.newSlot z i s))
    (fun i => (clip_measurable _).comp (newSlot_measurable w z i))
  exact (h1.sub h2).pow_const 2

private lemma errPlanted_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (hH : 0 < R.H) (hr : 0 < R.r)
    (hr1 : R.r ≤ 1) (hA : 1 ≤ R.A) (hL : 1 ≤ R.L) (s : Sample R.D) :
    |errPlanted w z s| ≤
      ((∑ i, |w.coeff z i|)*(8/R.r)^w.h + (∑ i, |w.coeff z i|)*R.L^w.h)^2 := by
  have hB : (1:ℝ) ≤ 8/R.r := by rw [le_div_iff₀ hr]; linarith
  have h1 := poly_abs_bound w z (fun i => w.newSlot z i s) (8/R.r) hB
    (fun i => newSlot_bound w z hH hr hr1 hA i s)
  have h2 := poly_abs_bound w z (fun i => SKUpper.clip R.L (w.newSlot z i s)) R.L hL
    (fun i => clip_abs_le_bound (by linarith))
  have h3 : |w.poly z (fun i => w.newSlot z i s) - w.screened z (fun i => w.newSlot z i s)| ≤
      (∑ i, |w.coeff z i|)*(8/R.r)^w.h + (∑ i, |w.coeff z i|)*R.L^w.h :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  unfold errPlanted
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

private lemma slotLoss_nonneg {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (i : Fin w.h) (ω : Path.Point R.D) :
    0 ≤ w.slotLoss z i ω := by
  unfold GrowthInput.slotLoss jointSideAverage
  exact integral_nonneg fun _ => sq_nonneg _

private lemma errFull_ignores {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) :
    IgnoresMovingPair (D := R.D) (errFull w z) (none,false) (none,true) := by
  intro t t' hag
  have e : (fun i => w.oldSlot z i t) = (fun i => w.oldSlot z i t') := by
    funext i
    unfold GrowthInput.oldSlot GrowthInput.charge
    rw [hag (some i,false) (by simp) (by simp), hag (some i,true) (by simp) (by simp)]
  unfold errFull
  simp only [e]

set_option maxHeartbeats 1000000 in
private theorem tele_row {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (j k : ℕ)
    (hk : 2*j+6 ≤ k) (hSpine : SpineReadoutStatement)
    (hSc : growthScales R j) (hOr : growthOrders R j) (hEx : growthExpansion R j)
    (hSM : growthSlotMoments R j) (hCo : growthCoefficients R j)
    (hScr : growthScreen R j) (hSL : growthSlotLoss R j) : growthTelescoping R k := by
  obtain ⟨hN2, hDN, -, -, -, hr, hr1, hA, -, hH, -, -, -, -, hWC, hVC, -, -, -⟩ := hSc
  obtain ⟨-, -, -, -, hT2, hL2, hroot⟩ := hOr
  intro w
  have hPhys : IsProbabilityMeasure (physicalLaw R.D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hLaw : IsProbabilityMeasure (Path.law R.D) := by unfold Path.law; infer_instance
  have hL1 : (1:ℝ) ≤ R.L := by linarith
  have hDN2 : 2 ≤ R.D.N := by rw [hDN]; exact hN2
  have hTroot := le_trans ((Nat.cast_le (α := ℝ)).mpr
    (show 2*R.tailOrder ≤ 20*R.order+2*R.tailOrder+16384 by omega)) hroot
  have hh : w.h ≤ R.m+2 := by
    show R.m + w.seed ≤ R.m+2
    rcases w.kind with h|⟨h,_⟩ <;> omega
  filter_upwards [w.domain, hScr w, hSM w, hCo w] with z hdom hscr hsm hco
  have hx : w.times z ∈ w.weak := hdom
  obtain ⟨-, hfull, -, hpl⟩ := hEx w z
  set Pc := ∑ i, |w.coeff z i| with hPc
  set C := ((w.h:ℝ)+1)*Pc^2*((w.h:ℝ)*R.L^(2*w.h)) with hC
  have hpt := loss_pointwise w z C (screened_lip w z hL1) hfull hpl

  obtain ⟨hE1int, hE1eq, -⟩ :=
    hSpine R.D w.ht hDN2 hWC hVC w.h (w.times z) hx (errFull w z) (errFull_ignores w z)
  have hspin := spinLaw_probability (trialCompleted R.D w.ht.1) R.D.profile.val R.D.s
    (shapeOf (jointTree (w.times z))).1 (shapeOf (jointTree (w.times z))).2
  have := outcomeSingleton (S := Configuration R.D.N) (shapeOf (jointTree (w.times z))).1
  have hsc1 := hscr (Outcome (Configuration R.D.N) (shapeOf (jointTree (w.times z))).1)
    (spinLaw (trialCompleted R.D w.ht.1) R.D.profile.val R.D.s
      (shapeOf (jointTree (w.times z))).1 (shapeOf (jointTree (w.times z))).2)
    (fun i σ => w.oldSlot z i (fun o => readName (shapeOf (jointTree (w.times z))).1 σ (Sum.inl o)))
    (fun i σ => w.oldSlot z i (fun o => readName (shapeOf (jointTree (w.times z))).1 σ (Sum.inl o)))
    (fun i => ⟨measurable_of_countable _, measurable_of_countable _⟩)
    (fun i x => ⟨oldSlot_bound w z hH hr hr1 hA i _, by simp only [sub_self, abs_zero]; positivity⟩)
    (fun i => (hsm i R.tailOrder hT2 hTroot).1)
  have hE1 : ∫ ω, jointSideAverage R.D (w.times z) (errFull w z) ω ∂Path.law R.D ≤ R.r^20 := by
    rw [← hE1eq]
    exact hsc1.2

  have hsc2 := hscr (Sample R.D) (physicalLaw R.D) (fun i => w.newSlot z i)
    (fun i => w.newSlot z i)
    (fun i => ⟨newSlot_measurable w z i, newSlot_measurable w z i⟩)
    (fun i x => ⟨newSlot_bound w z hH hr hr1 hA i x, by simp only [sub_self, abs_zero]; positivity⟩)
    (fun i => (hsm i R.tailOrder hT2 hTroot).2)
  have hE3m := errPlanted_measurable w z
  have hE3 : ∫ ω, errPlanted w z ω ∂Path.law R.D ≤ R.r^20 := by
    rw [integralCompletion (physicalLaw R.D) hE3m]
    exact hsc2.2
  have hE3mP : Measurable (fun ω : Path.Point R.D => errPlanted w z ω) :=
    hE3m.comp (Path.measurable_sample R.D)
  have hE3int : Integrable (fun ω : Path.Point R.D => errPlanted w z ω) (Path.law R.D) :=
    Integrable.of_bound hE3mP.aestronglyMeasurable _
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact errPlanted_bound w z hH hr hr1 hA hL1 ω)

  have hSLi : ∀ i, Integrable (w.slotLoss z i) (Path.law R.D) := fun i => (hSL w z hx i).1
  have hSum : Integrable (fun ω => C * ∑ i, w.slotLoss z i ω) (Path.law R.D) :=
    (integrable_finsetSum _ fun i _ => hSLi i).const_mul C
  have hg : Integrable (fun ω => 3*(jointSideAverage R.D (w.times z) (errFull w z) ω +
      C * ∑ i, w.slotLoss z i ω + errPlanted w z ω)) (Path.law R.D) :=
    ((hE1int.add hSum).add hE3int).const_mul 3

  have hlossm : Measurable (w.loss z) := by
    have h1 := side_measurable R.D (w.times z) (w.full z)
    have h2 : Measurable (w.planted z) := by
      rw [show w.planted z = fun s => w.poly z (fun i => w.newSlot z i s) from funext hpl]
      exact poly_measurable w z _ (newSlot_measurable w z)
    exact (h1.sub (h2.comp (Path.measurable_sample R.D))).pow_const 2
  have hlossnn : ∀ ω, 0 ≤ w.loss z ω := fun ω => by
    unfold GrowthInput.loss; exact sq_nonneg _
  have hlossint : Integrable (w.loss z) (Path.law R.D) :=
    hg.mono' hlossm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hlossnn ω)]
      exact hpt ω)
  refine ⟨hlossint, ?_⟩
  have hmono := integral_mono hlossint hg hpt
  have i0 : ∫ ω, 3*(jointSideAverage R.D (w.times z) (errFull w z) ω +
      C * ∑ i, w.slotLoss z i ω + errPlanted w z ω) ∂Path.law R.D =
      3 * ∫ ω, (jointSideAverage R.D (w.times z) (errFull w z) ω +
      C * ∑ i, w.slotLoss z i ω + errPlanted w z ω) ∂Path.law R.D :=
    integral_const_mul _ _
  have i1 : ∫ ω, (jointSideAverage R.D (w.times z) (errFull w z) ω +
      C * ∑ i, w.slotLoss z i ω + errPlanted w z ω) ∂Path.law R.D =
      ∫ ω, (jointSideAverage R.D (w.times z) (errFull w z) ω +
        C * ∑ i, w.slotLoss z i ω) ∂Path.law R.D +
      ∫ ω, errPlanted w z ω ∂Path.law R.D :=
    integral_add (f := fun ω => jointSideAverage R.D (w.times z) (errFull w z) ω +
        C * ∑ i, w.slotLoss z i ω) (g := fun ω : Path.Point R.D => errPlanted w z ω)
      (hE1int.add hSum) hE3int
  have i2 : ∫ ω, (jointSideAverage R.D (w.times z) (errFull w z) ω +
        C * ∑ i, w.slotLoss z i ω) ∂Path.law R.D =
      ∫ ω, jointSideAverage R.D (w.times z) (errFull w z) ω ∂Path.law R.D +
      ∫ ω, C * ∑ i, w.slotLoss z i ω ∂Path.law R.D :=
    integral_add (f := fun ω => jointSideAverage R.D (w.times z) (errFull w z) ω)
      (g := fun ω => C * ∑ i, w.slotLoss z i ω) hE1int hSum
  have i3 : ∫ ω, C * ∑ i, w.slotLoss z i ω ∂Path.law R.D =
      C * ∑ i, ∫ ω, w.slotLoss z i ω ∂Path.law R.D := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hSLi i)]
  rw [i0, i1, i2, i3] at hmono
  have hSig : 0 ≤ ∑ i, ∫ ω, w.slotLoss z i ω ∂Path.law R.D :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => slotLoss_nonneg w z i ω
  have hPc0 : 0 ≤ Pc := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hprice := real_price R.m j k w.h hh hk Pc hPc0 hco.1
  have hCk : 3*C ≤ R.price k * R.L^(2*w.h) := by
    have hLp : 0 ≤ R.L^(2*w.h) := by positivity
    calc 3*C = (3*(((w.h:ℝ)+1)*Pc^2*(w.h:ℝ)))*R.L^(2*w.h) := by rw [hC]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprice hLp
  have hfin := mul_le_mul_of_nonneg_right hCk hSig
  nlinarith [hmono, hE1, hE3, hfin]

public theorem GrowthTelescoping : SKSharp.GrowthTelescopingStatement := by
  intro hSpine p j
  refine Filter.eventually_atTop.2 ⟨2*j+6, fun k hk => Filter.Eventually.of_forall
    fun N R hR => ?_⟩
  obtain ⟨⟨⟨⟨hSc, -⟩, hOr, -⟩, ⟨hEx, -⟩, -, hSM, hCo⟩, hScr, hSL⟩ := hR
  exact tele_row R j k hk hSpine hSc hOr hEx hSM hCo hScr hSL

end
end SKSharp.Short.Proofs
