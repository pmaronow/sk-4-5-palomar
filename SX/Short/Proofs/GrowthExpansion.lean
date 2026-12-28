module
public import SX.Short.Statements.GrowthBlocks

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

noncomputable section

private lemma finRange_getElem_some (h a : ℕ) (ha : a < h) :
    (List.finRange h)[a]? = some ⟨a, ha⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using ha)]
  simp

private lemma finRange_take_succ (h a : ℕ) (ha : a < h) :
    (List.finRange h).take (a + 1) = (List.finRange h).take a ++ [⟨a, ha⟩] := by
  rw [List.take_add_one, finRange_getElem_some h a ha]
  simp

private lemma finRange_take_full (h : ℕ) : (List.finRange h).take h = List.finRange h := by
  simp

private lemma foldl_map_fst {A B ι : Type} (π : A → B) (F : A → ι → A) (Φ : B → ι → B)
    (hF : ∀ a i, π (F a i) = Φ (π a) i) (L : List ι) (a : A) :
    π (L.foldl F a) = L.foldl Φ (π a) := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => rw [List.foldl_cons, List.foldl_cons, ih, hF]

private lemma sum_fin_succ_split (h : ℕ) (f : Fin (h + 1) → ℝ) :
    ∑ i : Fin (h + 1), f i =
      ∑ i ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < h), f i
        + f (Fin.last h) := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp

private lemma range_succ_eq (h l i : ℕ) (hl : l < h) (hi : i ≤ l) :
    (Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < l + 1) =
      insert (⟨l, hl⟩ : Fin h)
        ((Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < l)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  constructor <;> intro hh <;> omega

private lemma range_self_eq (h l : ℕ) :
    (Finset.univ : Finset (Fin h)).filter (fun j => l ≤ j.val ∧ j.val < l) = ∅ := by
  ext j
  simp

private lemma track_expansion {X : Type} (h : ℕ) (κ : Fin (h + 1) → ℝ) (V : Fin h → X → ℝ)
    (cc : ℕ → ℝ) (G : ℕ → X → ℝ)
    (hκ : ∀ i : Fin (h + 1), i.val < h → κ i = (if i.val = 0 then 1 else 0) - cc i.val)
    (hG0 : ∀ t, G 0 t = 1)
    (hGs : ∀ (l : ℕ) (hl : l < h) (t : X), G (l + 1) t = (G l t - cc l) * V ⟨l, hl⟩ t) :
    ∀ l, l ≤ h → ∀ t : X, G l t =
      ∑ i ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l),
        κ i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i.val ≤ j.val ∧ j.val < l),
          V j t
      + (if l = 0 then 1 else 0) := by
  intro l
  induction l with
  | zero => intro _ t; simp [hG0]
  | succ l ih =>
    intro hlh t
    have hl : l < h := by omega
    have hl' : l < h + 1 := by omega
    have hF : (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l + 1) =
        insert (⟨l, hl'⟩ : Fin (h + 1))
          ((Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor <;> intro hh <;> omega
    have hnot : (⟨l, hl'⟩ : Fin (h + 1)) ∉
        (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l) := by
      simp
    have hprod : ∀ i : ℕ, i ≤ l →
        ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < l + 1), V j t
          = V ⟨l, hl⟩ t *
            ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < l), V j t := by
      intro i hi
      have hnot' : (⟨l, hl⟩ : Fin h) ∉
          (Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < l) := by
        simp
      rw [range_succ_eq h l i hl hi, Finset.prod_insert hnot']
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l),
          κ i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
            (fun j => i.val ≤ j.val ∧ j.val < l + 1), V j t
        = (∑ i ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < l),
            κ i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
              (fun j => i.val ≤ j.val ∧ j.val < l), V j t) * V ⟨l, hl⟩ t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hprod i.val (le_of_lt (Finset.mem_filter.mp hi).2)]
      ring
    have hlast : ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
        (fun j => l ≤ j.val ∧ j.val < l + 1), V j t = V ⟨l, hl⟩ t := by
      rw [hprod l le_rfl, range_self_eq h l, Finset.prod_empty, mul_one]
    have hκl := hκ ⟨l, hl'⟩ hl
    rw [hGs l hl t, ih (by omega) t, hF, Finset.sum_insert hnot, hsum]
    have h10 : (if l + 1 = 0 then (1:ℝ) else 0) = 0 := by simp
    rw [hlast, hκl, h10]
    ring

private lemma poly_split (h : ℕ) (κ : Fin (h + 1) → ℝ) (v : Fin h → ℝ) :
    ∑ i : Fin (h + 1), κ i *
        ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i.val ≤ j.val ∧ j.val < h), v j
      = ∑ i ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun i => i.val < h),
          κ i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i.val ≤ j.val ∧ j.val < h),
            v j
        + κ (Fin.last h) := by
  have key := sum_fin_succ_split h
    (fun i => κ i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
      (fun j => i.val ≤ j.val ∧ j.val < h), v j)
  simp only [Fin.val_last, range_self_eq, Finset.prod_empty, mul_one] at key
  exact key

private def gxStep (D : Trial) (ht : 0 < D.ρ) (h n : ℕ) (x : JointTimes h) (seed : ℕ)
    (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
  (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
      (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)),
   fun w => (a.2.1 w - c) * SKUpper.clip L
      (shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
        (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))),
   fun s => (a.2.2 s - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
      (rawPlanted D (x.1 i) s))

private def gxInit (D : Trial) (h n : ℕ) : JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  (fun _ => 1, fun _ => 1, fun _ => 1)

private def gxPre (D : Trial) (ht : 0 < D.ρ) (h n : ℕ) (x : JointTimes h) (seed : ℕ)
    (clipped : Bool) (H W L : ℝ) (l : ℕ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  ((List.finRange h).take l).foldl (gxStep D ht h n x seed clipped H W L) (gxInit D h n)

private def gxFin (D : Trial) (ht : 0 < D.ρ) (h n : ℕ) (x : JointTimes h) (seed : ℕ)
    (clipped centered : Bool) (H W L : ℝ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let a := gxPre D ht h n x seed clipped H W L h
  let c := if centered then jointExpect D ht (jointTree x) a.1 else 0
  (fun w => a.1 w - c, fun w => a.2.1 w - c, fun s => a.2.2 s - c)

private lemma view_eq (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h) (n seed : ℕ)
    (clipped centered : Bool) (H W L : ℝ) :
    shortGrowthViews D ht x n seed clipped centered H W L =
      gxFin D ht h n x seed clipped centered H W L := by
  unfold shortGrowthViews gxFin gxPre
  rw [finRange_take_full]
  rfl

private lemma gxPre_fst {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (l : ℕ) :
    (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).1 =
      w.partialTest z l :=
  foldl_map_fst Prod.fst (gxStep R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L)
    (fun g i => fun t => (g t - (if i.val < w.seed then 0 else w.ev z g)) * w.oldSlot z i t)
    (fun _ _ => rfl) ((List.finRange w.h).take l) (gxInit R.D w.h w.n)

private lemma gxStep_snd_apply {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (a : JointTest w.h R.D.N × JointTest w.h w.n × (Sample R.D → ℝ))
    (i : Fin w.h) (t : JointName w.h → Configuration w.n) :
    (gxStep R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L a i).2.1 t =
      (a.2.1 t - (if i.val < w.seed then 0 else w.ev z a.1)) *
        SKUpper.clip R.L (w.cutSlot z i t) := rfl

private lemma gxStep_thd_apply {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (a : JointTest w.h R.D.N × JointTest w.h w.n × (Sample R.D → ℝ))
    (i : Fin w.h) (s : Sample R.D) :
    (gxStep R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L a i).2.2 s =
      (a.2.2 s - (if i.val < w.seed then 0 else w.ev z a.1)) * w.newSlot z i s := rfl

private lemma gxPre_succ {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (l : ℕ) (hl : l < w.h) :
    gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L (l + 1) =
      gxStep R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L
        (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l) ⟨l, hl⟩ := by
  unfold gxPre
  rw [finRange_take_succ w.h l hl, List.foldl_append]
  rfl

private lemma gx_zero_snd {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration w.n) :
    (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L 0).2.1 t = 1 := by
  simp [gxPre, gxInit]

private lemma gx_zero_thd {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (s : Sample R.D) :
    (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L 0).2.2 s = 1 := by
  simp [gxPre, gxInit]

private lemma partial_zero {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration R.D.N) : w.partialTest z 0 t = 1 := by
  unfold GrowthInput.partialTest
  simp

private lemma partial_succ {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (l : ℕ) (hl : l < w.h) (t : JointName w.h → Configuration R.D.N) :
    w.partialTest z (l + 1) t =
      (w.partialTest z l t - (if l < w.seed then 0 else w.ev z (w.partialTest z l))) *
        w.oldSlot z ⟨l, hl⟩ t := by
  unfold GrowthInput.partialTest
  rw [finRange_take_succ w.h l hl, List.foldl_append]
  rfl

private lemma cut_rec {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (l : ℕ) (hl : l < w.h) (t : JointName w.h → Configuration w.n) :
    (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L (l + 1)).2.1 t =
      ((gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.1 t
        - (if l < w.seed then 0 else w.ev z (w.partialTest z l))) *
        SKUpper.clip R.L (w.cutSlot z ⟨l, hl⟩ t) := by
  rw [gxPre_succ w z l hl, gxStep_snd_apply, gxPre_fst]

private lemma planted_rec {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (l : ℕ) (hl : l < w.h) (s : Sample R.D) :
    (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L (l + 1)).2.2 s =
      ((gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.2 s
        - (if l < w.seed then 0 else w.ev z (w.partialTest z l))) *
        w.newSlot z ⟨l, hl⟩ s := by
  rw [gxPre_succ w z l hl, gxStep_thd_apply, gxPre_fst]

private lemma seed_facts {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) :
    0 < w.seed ∧ w.h = R.m + w.seed := by
  refine ⟨?_, rfl⟩
  rcases w.kind with h1 | ⟨h1, _⟩ <;> omega

private lemma coeff_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (i : Fin (w.h + 1)) (hi : i.val < w.h) :
    w.coeff z i = (if i.val = 0 then 1 else 0) -
      (if i.val < w.seed then 0 else w.ev z (w.partialTest z i.val)) := by
  obtain ⟨hs, hh⟩ := seed_facts w
  have hne : i.val ≠ w.h := by omega
  unfold GrowthInput.coeff
  by_cases h0 : i.val = 0
  · have hs' : 0 < w.seed := hs
    simp [h0, hs']
  · by_cases hs' : i.val < w.seed
    · simp [h0, hs']
    · simp [h0, hs', hne]

private lemma coeff_last {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) :
    w.coeff z (Fin.last w.h) = -(if w.centered then w.ev z (w.partialTest z w.h) else 0) := by
  obtain ⟨hs, hh⟩ := seed_facts w
  have hne : w.h ≠ 0 := by omega
  have hlt : ¬ (w.h < w.seed) := by omega
  unfold GrowthInput.coeff
  simp only [Fin.val_last]
  simp only [hne, ↓reduceIte]
  cases hc : w.centered <;> simp [hlt]

private lemma partial_expansion {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) :
    ∀ l, l ≤ w.h → ∀ t, w.partialTest z l t =
      ∑ i ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun i => i.val < l),
        w.coeff z i * ∏ j ∈ w.range i.val l, w.oldSlot z j t + if l = 0 then 1 else 0 :=
  track_expansion w.h (w.coeff z) (fun j => w.oldSlot z j)
    (fun l => if l < w.seed then 0 else w.ev z (w.partialTest z l))
    (fun l => w.partialTest z l) (coeff_eq w z) (fun t => partial_zero w z t)
    (fun l hl t => partial_succ w z l hl t)

private lemma cut_expansion {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) :
    ∀ l, l ≤ w.h → ∀ t : JointName w.h → Configuration w.n,
      (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.1 t =
        ∑ i ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun i => i.val < l),
          w.coeff z i * ∏ j ∈ w.range i.val l, SKUpper.clip R.L (w.cutSlot z j t)
        + if l = 0 then 1 else 0 :=
  track_expansion w.h (w.coeff z) (fun j t' => SKUpper.clip R.L (w.cutSlot z j t'))
    (fun l => if l < w.seed then 0 else w.ev z (w.partialTest z l))
    (fun l => (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.1)
    (coeff_eq w z) (fun t => gx_zero_snd w z t) (fun l hl t => cut_rec w z l hl t)

private lemma planted_expansion {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) :
    ∀ l, l ≤ w.h → ∀ s : Sample R.D,
      (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.2 s =
        ∑ i ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun i => i.val < l),
          w.coeff z i * ∏ j ∈ w.range i.val l, w.newSlot z j s
        + if l = 0 then 1 else 0 :=
  track_expansion w.h (w.coeff z) (fun j s' => w.newSlot z j s')
    (fun l => if l < w.seed then 0 else w.ev z (w.partialTest z l))
    (fun l => (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L l).2.2)
    (coeff_eq w z) (fun s => gx_zero_thd w z s) (fun l hl s => planted_rec w z l hl s)

private lemma full_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration R.D.N) :
    w.full z t =
      (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).1 t
        - (if w.centered then
            w.ev z (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).1
           else 0) :=
  congrArg (fun q => q.1 t)
    (view_eq R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered R.H R.W R.L)

private lemma cut_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration w.n) :
    w.cut z t =
      (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).2.1 t
        - (if w.centered then
            w.ev z (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).1
           else 0) :=
  congrArg (fun q => q.2.1 t)
    (view_eq R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered R.H R.W R.L)

private lemma planted_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (s : Sample R.D) :
    w.planted z s =
      (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).2.2 s
        - (if w.centered then
            w.ev z (gxPre R.D w.ht.1 w.h w.n (w.times z) w.seed w.clipped R.H R.W R.L w.h).1
           else 0) :=
  congrArg (fun q => q.2.2 s)
    (view_eq R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered R.H R.W R.L)

private lemma full_formula {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration R.D.N) :
    w.full z t = w.poly z (fun i => w.oldSlot z i t) := by
  obtain ⟨hs, hh⟩ := seed_facts w
  have hne : w.h ≠ 0 := by omega
  have hv := full_eq w z t
  have hG := partial_expansion w z w.h le_rfl t
  have h1 := poly_split w.h (w.coeff z) (fun j => w.oldSlot z j t)
  have hl := coeff_last w z
  simp only [hne, ↓reduceIte, add_zero] at hG
  unfold GrowthInput.range at hG
  rw [hv, gxPre_fst]
  unfold GrowthInput.poly GrowthInput.range
  beta_reduce
  linarith

private lemma cut_formula {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : JointName w.h → Configuration w.n) :
    w.cut z t = w.poly z (fun i => SKUpper.clip R.L (w.cutSlot z i t)) := by
  obtain ⟨hs, hh⟩ := seed_facts w
  have hne : w.h ≠ 0 := by omega
  have hv := cut_eq w z t
  have hG := cut_expansion w z w.h le_rfl t
  have h1 := poly_split w.h (w.coeff z) (fun j => SKUpper.clip R.L (w.cutSlot z j t))
  have hl := coeff_last w z
  simp only [hne, ↓reduceIte, add_zero] at hG
  unfold GrowthInput.range at hG
  rw [hv, gxPre_fst]
  unfold GrowthInput.poly GrowthInput.range
  beta_reduce
  linarith

private lemma planted_formula {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (s : Sample R.D) :
    w.planted z s = w.poly z (fun i => w.newSlot z i s) := by
  obtain ⟨hs, hh⟩ := seed_facts w
  have hne : w.h ≠ 0 := by omega
  have hv := planted_eq w z s
  have hG := planted_expansion w z w.h le_rfl s
  have h1 := poly_split w.h (w.coeff z) (fun j => w.newSlot z j s)
  have hl := coeff_last w z
  simp only [hne, ↓reduceIte, add_zero] at hG
  unfold GrowthInput.range at hG
  rw [hv, gxPre_fst]
  unfold GrowthInput.poly GrowthInput.range
  beta_reduce
  linarith

private lemma growth_key {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (k : ℕ) :
    SKSharp.growthExpansion R k := by
  unfold SKSharp.growthExpansion
  intro w z
  exact ⟨fun l hl t => partial_expansion w z l hl t,
    fun t => full_formula w z t,
    fun t => cut_formula w z t,
    fun s => planted_formula w z s⟩

public theorem GrowthExpansion : SKSharp.GrowthExpansionStatement := by
  unfold SKSharp.GrowthExpansionStatement SKSharp.GrowthReady
  intro p
  exact Filter.Eventually.of_forall fun k =>
    Filter.Eventually.of_forall fun N => fun R => growth_key R k

end

end SKSharp.Short.Proofs
