module
public import SX.Short.Statements.GrowthBlocks

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Sites

private theorem overlap_perm_aux (N : ℕ) (π : Equiv.Perm (Fin N)) (a b : Fin N → Bool) :
    overlap N (siteSpinPermutation π a) (siteSpinPermutation π b) = overlap N a b := by
  unfold overlap
  congr 1
  exact Equiv.sum_comp π (fun i => Paper.spinSign (a i) * Paper.spinSign (b i))

private theorem cast_cancel_aux {a b : ℕ} (e : a = b) (u : Configuration a) :
    CompactRow.castConfiguration e.symm (CompactRow.castConfiguration e u) = u := by
  subst e
  rfl

private theorem cast_perm_aux {a b : ℕ} (e : a = b) (π : Equiv.Perm (Fin a)) :
    ∃ π' : Equiv.Perm (Fin b), ∀ u : Configuration a,
      CompactRow.castConfiguration e (siteSpinPermutation π u)
        = siteSpinPermutation π' (CompactRow.castConfiguration e u) := by
  subst e
  exact ⟨π, fun _ => rfl⟩

private theorem overlap_rest_aux {M n : ℕ} (hn : 0 < n) (hM : M = n + 1)
    (u v : Configuration M) :
    |overlap n (SKRow.restConfiguration (CompactRow.castConfiguration hM u))
        (SKRow.restConfiguration (CompactRow.castConfiguration hM v))
        - overlap M u v| ≤ 2 / ((n:ℝ) + 1) := by
  have h := SKRow.restOverlap_error hn (CompactRow.castConfiguration hM u)
    (CompactRow.castConfiguration hM v)
  rw [CompactRow.overlap_cast hM u v] at h
  exact h

private theorem diff_aux {a b E ε : ℝ} (h : |b - a| ≤ ε) :
    |(a - E) - (b - E)| ≤ ε := by
  have e : (a - E) - (b - E) = -(b - a) := by ring
  rw [e, abs_neg]
  exact h

private theorem radius_pow_aux (M : ℕ) (hM : 0 < M) :
    SKSharp.radius M ^ 5 * (M:ℝ) = 1 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : (SKSharp.radius M) ^ 5 = (M:ℝ)⁻¹ := by
    unfold SKSharp.radius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM'.le]
    have e5 : -(1/5:ℝ) * ((5:ℕ):ℝ) = -1 := by norm_num
    rw [e5, Real.rpow_neg_one]
  rw [h1, inv_mul_cancel₀ hM'.ne']

private theorem clip_lip_aux (H a b : ℝ) :
    |SKUpper.clip H a - SKUpper.clip H b| ≤ |a - b| := by
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : b - a ≤ |a - b| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h3 : 0 ≤ |a - b| := abs_nonneg _
  unfold SKUpper.clip
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

private theorem slot_lip_aux (D : SKUpper.Trial) (H W : ℝ) (hH : 0 < H) (hHW : H ≤ W)
    (flag : Bool) (q : SKUpper.Level) (x y : ℝ) :
    |SKSharp.shortGrowthSlot D H W flag q x - SKSharp.shortGrowthSlot D H W flag q y|
      ≤ |x - y| / H := by
  have hW : 0 < W := lt_of_lt_of_le hH hHW
  unfold SKSharp.shortGrowthSlot
  split_ifs with hc
  · rw [← sub_div, abs_div, abs_of_pos hH]
    have hnum : |(SKUpper.clip H x - UpperFlank.clipMeanAt D H q) -
          (SKUpper.clip H y - UpperFlank.clipMeanAt D H q)| ≤ |x - y| := by
      have he : (SKUpper.clip H x - UpperFlank.clipMeanAt D H q) -
          (SKUpper.clip H y - UpperFlank.clipMeanAt D H q) = SKUpper.clip H x - SKUpper.clip H y := by ring
      rw [he]
      exact clip_lip_aux H x y
    exact div_le_div_of_nonneg_right hnum hH.le
  · rw [← sub_div, abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hH hHW

private theorem final_aux {d H r N : ℝ} (hN : 0 < N) (hH : 0 < H) (hr : 0 < r)
    (hrH : r ≤ H) (hr5 : r ^ 5 * N = 1) (hd : d ≤ 2 / N) :
    d / H ≤ 2 * r ^ 4 := by
  have h1 : d / H ≤ (2 / N) / H := div_le_div_of_nonneg_right hd hH.le
  have h2 : (2 / N) / H ≤ 2 * r ^ 4 := by
    rw [div_div, div_le_iff₀ (mul_pos hN hH)]
    have h3 : r ^ 4 * N * r ≤ r ^ 4 * N * H :=
      mul_le_mul_of_nonneg_left hrH (mul_nonneg (pow_nonneg hr.le 4) hN.le)
    nlinarith
  exact h1.trans h2

private theorem fold_fst_aux {T X ι : Type} (P : T → Prop) (f : T × X → ι → T × X)
    (hf : ∀ (a : T × X) (i : ι), P a.1 → P (f a i).1) :
    ∀ (l : List ι) (init : T × X), P init.1 → P (l.foldl f init).1
  | [], _, h => h
  | i :: l, init, h => fold_fst_aux P f hf l (f init i) (hf init i h)

private def PermInv (h N : ℕ) (g : (JointName h → Configuration N) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (t : JointName h → Configuration N),
    g (fun o => siteSpinPermutation π (t o)) = g t

private theorem view_perm_aux (D : SKUpper.Trial) (ht : 0 < D.ρ) {h : ℕ}
    (x : JointTimes h) (n seed : ℕ) (clipped centered : Bool) (H W L : ℝ)
    (π : Equiv.Perm (Fin D.N)) (t : JointName h → Configuration D.N) :
    (SKSharp.shortGrowthViews D ht x n seed clipped centered H W L).1
        (fun o => siteSpinPermutation π (t o))
      = (SKSharp.shortGrowthViews D ht x n seed clipped centered H W L).1 t := by
  unfold SKSharp.shortGrowthViews
  dsimp only
  congr 1
  refine (fold_fst_aux (PermInv h D.N) _ ?_ _ _ ?_) π t
  · intro a i ha π' t'
    dsimp only
    rw [ha π' t', overlap_perm_aux]
  · intro π' t'
    rfl

public theorem GrowthInvariant : SKSharp.GrowthInvariantStatement := by
  intro p j
  refine Filter.Eventually.of_forall (fun k => Filter.Eventually.of_forall
    (fun N R hR => ?_))
  obtain ⟨hbase, hexp⟩ := hR
  obtain ⟨⟨hscales, -⟩, -⟩ := hbase
  obtain ⟨_hN2, _hDN, _hβ, _hρ, _hMT, _hr0, _hr1, hA1, _hv, hH0, hHW, _hrest⟩ := hscales
  unfold SKSharp.growthInvariant
  intro w z
  have hDpos : 0 < R.D.N := by
    rw [w.hN]
    exact Nat.succ_pos _
  have hcast : ((R.D.N : ℕ) : ℝ) = (w.n : ℝ) + 1 := by
    rw [w.hN, Nat.cast_add, Nat.cast_one]
  have hr5 : SKSharp.radius R.D.N ^ 5 * ((w.n : ℝ) + 1) = 1 := by
    rw [← hcast]
    exact radius_pow_aux R.D.N hDpos
  have hrpos : 0 < R.r := SKSharp.radius_pos hDpos
  have hrH : R.r ≤ R.H := by
    show R.r ≤ R.r * R.A ^ (1/250 : ℝ)
    exact le_mul_of_one_le_right hrpos.le (Real.one_le_rpow hA1 (by norm_num))
  have hNpos : (0:ℝ) < (w.n : ℝ) + 1 := by positivity
  have hformula := hexp w z
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro t
    show w.full z (CompactRow.castConfiguration w.hN.symm ∘
        (CompactRow.castConfiguration w.hN ∘ t)) = w.full z t
    have hcomp : CompactRow.castConfiguration w.hN.symm ∘
        (CompactRow.castConfiguration w.hN ∘ t) = t := by
      funext o
      exact cast_cancel_aux w.hN (t o)
    rw [hcomp]
  ·
    intro π t
    obtain ⟨π', hπ'⟩ := cast_perm_aux w.hN.symm π
    have key : ∀ v : JointName w.h → Configuration R.D.N,
        w.full z (fun o => siteSpinPermutation π' (v o)) = w.full z v :=
      fun v => view_perm_aux R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered
        R.H R.W R.L π' v
    show w.full z (CompactRow.castConfiguration w.hN.symm ∘
        (fun o => siteSpinPermutation π (t o)))
        = w.full z (CompactRow.castConfiguration w.hN.symm ∘ t)
    have hinput : CompactRow.castConfiguration w.hN.symm ∘
        (fun o => siteSpinPermutation π (t o)) =
        (fun o => siteSpinPermutation π' ((CompactRow.castConfiguration w.hN.symm ∘ t) o)) := by
      funext o
      exact hπ' (t o)
    rw [hinput]
    exact key _
  ·
    intro t t' hagree
    have hslots : ∀ i : Fin w.h, w.oldSlot z i t = w.oldSlot z i t' := by
      intro i
      have hfalse := hagree (some i, false) (by simp) (by simp)
      have htrue := hagree (some i, true) (by simp) (by simp)
      simp [GrowthInput.oldSlot, GrowthInput.slot, GrowthInput.charge, hfalse, htrue]
    calc
      w.full z t = w.poly z (fun i => w.oldSlot z i t) := hformula.2.1 t
      _ = w.poly z (fun i => w.oldSlot z i t') := by
        congr 1
        funext i
        exact hslots i
      _ = w.full z t' := (hformula.2.1 t').symm
  ·
    intro i t
    show |w.slot z i (w.charge z i t) - w.slot z i (w.charge z i (w.rest t))|
        ≤ 2 * R.r ^ 4
    have hch : |w.charge z i t - w.charge z i (w.rest t)| ≤ 2 / ((w.n : ℝ) + 1) :=
      diff_aux (overlap_rest_aux w.hn w.hN (t (some i, false)) (t (some i, true)))
    have hlip := slot_lip_aux R.D R.H R.W hH0 hHW (w.flag i) ((w.times z).1 i)
      (w.charge z i t) (w.charge z i (w.rest t))
    exact hlip.trans (final_aux hNpos hH0 hrpos hrH hr5 hch)

end SKSharp.Short.Proofs
