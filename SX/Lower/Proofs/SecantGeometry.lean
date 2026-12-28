module
public import SX.Lower.Statements.Secant

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp SKSharp.Low SKSharp.Heat SKSharp.LowerFork SKSharp.Path
open scoped Classical

private theorem sg_comb_size {I : Type} (b : Placement.Observations I) :
    (Placement.comb b).size = 3 * b.length := by
  induction b with
  | nil => simp [Placement.comb, Spine.size]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp [Placement.comb, Spine.size, CompactForest.size, CompactTree.size,
      CompactTree.twig, ih]
    omega

private theorem sg_comb_strict {I : Type} (b : Placement.Observations I) (a : ClockLevel)
    (h : List.Pairwise (· < ·) (a :: b.map Prod.fst)) :
    Placement.StrictAt a ((Placement.comb b).plug (.leaf 0)) := by
  induction b generalizing a with
  | nil => simp [Placement.comb, Spine.plug]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    have hp := List.pairwise_cons.mp h
    have haq : a < q := hp.1 q (by simp)
    have ht : List.Pairwise (· < ·) (q :: b.map Prod.fst) := by simpa using hp.2
    simp only [Placement.comb, Spine.plug, CompactForest.append]
    rw [Placement.strict_fork]
    refine ⟨haq, ?_⟩
    rw [Placement.ordered_cons, Placement.ordered_cons, Placement.ordered_cons]
    exact ⟨Placement.strict_leaf _ _, Placement.strict_leaf _ _, ih q ht, trivial⟩

private theorem sg_comb_forks {I : Type} (b : Placement.Observations I) (z : ClockLevel)
    (hz : z ∈ ((Placement.comb b).plug (.leaf 0)).forkNodes) : z ∈ b.map Prod.fst := by
  induction b with
  | nil => simp [Placement.comb, Spine.plug, CompactTree.forkNodes] at hz
  | cons y b ih =>
    obtain ⟨q, c, d⟩ := y
    simp [Placement.comb, Spine.plug, CompactForest.append, CompactTree.forkNodes,
      CompactTree.forestForkNodes, CompactTree.twig] at hz
    rcases hz with rfl | hz
    · simp
    · simp [ih hz]

private theorem sg_comb_cut_mem {I : Type} (b : Placement.Observations I) (a : ClockLevel) :
    (Placement.comb b).cut a ∈ a :: b.map Prod.fst := by
  induction b generalizing a with
  | nil => simp [Placement.comb, Spine.cut]
  | cons y b ih =>
    obtain ⟨q, c, d⟩ := y
    have := ih q
    simp only [Placement.comb, Spine.cut, List.map_cons, List.mem_cons] at this ⊢
    tauto

private theorem sg_comb_cut_ge {I : Type} (b : Placement.Observations I) (a : ClockLevel)
    (h : List.Pairwise (· < ·) (a :: b.map Prod.fst)) :
    a ≤ (Placement.comb b).cut a ∧ ∀ q ∈ b.map Prod.fst, q ≤ (Placement.comb b).cut a := by
  induction b generalizing a with
  | nil => simp [Placement.comb, Spine.cut]
  | cons y b ih =>
    obtain ⟨q, c, d⟩ := y
    have hp := List.pairwise_cons.mp h
    have haq : a < q := hp.1 q (by simp)
    have ht : List.Pairwise (· < ·) (q :: b.map Prod.fst) := by simpa using hp.2
    obtain ⟨h1, h2⟩ := ih q ht
    simp only [Placement.comb, Spine.cut, List.map_cons, List.mem_cons]
    refine ⟨haq.le.trans h1, ?_⟩
    rintro r (rfl | hr)
    · exact h1
    · exact h2 r hr

private theorem sg_sigma_price (r : ℝ) (hr : 0 ≤ r) (j G C : ℕ) (hC : G + 23 ≤ C) :
    r * ((2:ℝ)^(16*(j+1)^2) * ((2:ℝ)^G * 2^7)) ≤ Sides.price j C * r := by
  rw [mul_comm r]
  apply mul_le_mul_of_nonneg_right _ hr
  unfold Sides.price
  have hm : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos j)
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem sg_span_price {r : ℝ} (hr : 0 ≤ r) (j C : ℕ) (hC : 44 ≤ C) :
    2 * shift r j + 200 * LowerFork.width r j ≤ Sides.price j C * r := by
  unfold shift LowerFork.width Sides.price
  have hm : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos j)
  have h1 : (2:ℝ)^(16*(j+1)^2) ≤ 2^(32*(j+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (4096:ℝ) * 2^(32*(j+1)^2) ≤ 2^(C*(j+1)^2) := by
    have h4 : (4096:ℝ) = 2^12 := by norm_num
    rw [h4, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h3 : (0:ℝ) ≤ 2^(32*(j+1)^2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr, mul_nonneg hr h3]

private theorem sg_strip_price {r : ℝ} (hr : 0 ≤ r) (j G C : ℕ) (hC : G + 44 ≤ C) :
    (2:ℝ)^G * (2 * shift r j) ≤ Sides.price j C * r := by
  unfold shift Sides.price
  have hm : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos j)
  have h2 : (2:ℝ)^G * 2048 * 2^(32*(j+1)^2) ≤ 2^(C*(j+1)^2) := by
    have h4 : (2048:ℝ) = 2^11 := by norm_num
    rw [h4, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

private theorem sg_fresh_price (A : ℝ) (j G : ℕ) :
    Real.sqrt A ≤ Sides.price j (G + 44 + ⌈Real.sqrt A⌉₊) := by
  unfold Sides.price
  have h1 : Real.sqrt A ≤ (⌈Real.sqrt A⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈Real.sqrt A⌉₊ : ℕ) : ℝ) ≤ (2:ℝ)^⌈Real.sqrt A⌉₊ := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hm : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos j)
  have h3 : (2:ℝ)^⌈Real.sqrt A⌉₊ ≤ 2^((G + 44 + ⌈Real.sqrt A⌉₊)*(j+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  linarith

private theorem sg_stage_range {r u W : ℝ} {d : ℕ} (hr : 0 ≤ r) (h : Sides.Stage r d u W) :
    0 ≤ u ∧ u ≤ 2 * shift r d := by
  rcases h with ⟨rfl, _⟩ | ⟨i, hi, hu, _⟩
  · exact ⟨le_rfl, by have := shift_nonneg hr d; linarith⟩
  · exact ⟨hu.1, hu.2.trans (by have := shift_mono_public hr hi; linarith)⟩

private theorem sg_offset {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool) :
    X.offset (row s) e = if e then 2*shift X.r s.length else shift X.r s.length := by
  cases s with
  | nil => rfl
  | cons a s => simp [Sample.offset, row]

private theorem sg_sigma {P : Parameters} {G : ℕ} (X : Sample P) (hG : X.Geo G)
    {x : ℝ} (hx : x ∈ X.region) {j : ℕ} (hj : j ≤ X.d) (y : ℝ)
    (hy : y ∈ Icc x (x + 2 * shift X.r j)) :
    Real.sqrt (replicaVariance X.D (Path.level y)) ≤
      X.r * ((2:ℝ)^(16*(j+1)^2) * ((2:ℝ)^G * 2^7)) := by
  have hn : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn
  have ht : 0 < X.D.ρ := X.ht.1
  have hst : Sides.Stage X.r j (y-x) (LowerFork.width X.r j) :=
    Or.inr ⟨j, le_rfl, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have hm := hG.localMoment j hj (y-x) (LowerFork.width X.r j) hst x hx 2 le_rfl
  have hmark : translatedMark (y-x) x = Path.level y := by
    unfold translatedMark; congr 1; ring
  rw [hmark] at hm
  have hw : 0 < LowerFork.width X.r j := by unfold LowerFork.width; positivity
  have hscale := Energy.replicaMoment_scale X.D (Path.level y) hw 2
  have hbase : Path.replicaMoment X.D (Path.level y) 1 2 =
      replicaVariance X.D (Path.level y) := by
    rw [← replica_centered_second X.D ht (Path.level y)]
    unfold Path.replicaMoment
    congr 1
    funext z
    rw [div_one, sq_abs]
    rfl
  have hK : ((2:ℝ)^G * ((2:ℕ):ℝ)^7) = (2:ℝ)^G * 2^7 := by norm_num
  rw [hK] at hm
  have hvar : replicaVariance X.D (Path.level y) ≤
      (LowerFork.width X.r j * ((2:ℝ)^G * 2^7))^2 := by
    rw [← hbase, hscale, mul_pow]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hroot := Real.sqrt_le_sqrt hvar
  rw [Real.sqrt_sq (by positivity)] at hroot
  refine hroot.trans_eq ?_
  unfold LowerFork.width
  ring

private theorem sg_atProfile (D : Trial) : atProfile D D.profile = D := by cases D; rfl

private theorem sg_vm_near {P : Parameters} {G : ℕ} (X : Sample P) (hG : X.Geo G)
    {x : ℝ} (hx : x ∈ X.region) {j : ℕ} (hj : j ≤ X.d) (y : ℝ)
    (hy : y ∈ Icc x (x + 2 * shift X.r j)) :
    |(varianceMap X.D (Path.level y) : ℝ) - y| ≤ 100 * LowerFork.width X.r j := by
  have hn : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn
  have hr1 : X.r ≤ 1 := radius_le hn
  have ht : 0 < X.D.ρ := X.ht.1
  have hsh : shift X.r j ≤ shift X.r X.d := shift_mono_public hr.le hj
  have hyD : y ∈ Icc x (x + 2 * shift X.r X.d) := ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨hyJ, hsupp, -⟩ := hG.supp x hx y hyD
  have hy01 : y ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hyJ.1, P.J.start], by linarith [hyJ.2, P.J.interior, P.J.top.2]⟩
  have hlev : ((Path.level y : Level) : ℝ) = y :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hy01)
  obtain ⟨i, hi, hxi⟩ := retainedRegion_witness
    (show x ∈ retainedRegion X.D P.J X.t X.L X.r P.η from hx)
  have hη := hG.fits.2 j hj
  have hwnn : 0 ≤ LowerFork.width X.r j := by unfold LowerFork.width; positivity
  have hsep := retained_separation hG.tiling ht hr hr1 hG.buf hi hxi j (by linarith)
  have hmean := hsep.2.2 y hy
  have hcl := (X.hc.2.2.2.2.2.2.2.2.2.2.1 (Path.level y) hsupp).2.2
  have hbl := blendRange X.D ht
  rw [hlev] at hcl
  have hreal : realMean X.D X.D.profile y = expectedSelfOverlap X.D (Path.level y) := by
    unfold realMean; rw [sg_atProfile]; rfl
  rw [hreal] at hmean
  rw [hcl]
  change |blend X.D * _| ≤ _
  rw [abs_mul, abs_of_nonneg hbl.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hbl.2.le).trans hmean

private theorem sg_free_Iic (D : Trial) (p : Level) :
    (freeMeasure D).real (Iic p) = cdf D p - D.s := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
    {r : Level | (r : ℝ) ≤ p}).toReal = _
  rw [QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property
      p.property, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (scalarFloor_cdf_lower D.profile.property p.property.1))]
  rfl

public theorem SecantGeometry : SKSharp.Low.SecantGeometryStatement := by
  intro _ P G
  refine ⟨G + 44 + ⌈Real.sqrt P.A⌉₊, ?_⟩
  intro X hG hC s hs x hx
  have hn : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn
  have ht : 0 < X.D.ρ := X.ht.1
  have hj : s.length ≤ X.d := hs.le
  have hdep : depth (row s) ≤ X.d := by simp [depth, row]; omega
  have hdepth : depth (row s) = s.length := by simp [depth, row]
  have hh0 : 0 < shift X.r s.length := by unfold shift; positivity
  have hshD : shift X.r s.length ≤ shift X.r X.d := shift_mono_public hr.le hj

  let e := trialClockEquiv X.D X.hc
  have he : (e : Level → Level) = varianceMap X.D := trialClockEquiv_eq X.D X.hc
  have hψ : ∀ p, e.symm (varianceMap X.D p) = p := by
    intro p; rw [← he]; exact e.symm_apply_apply p
  have hvm : StrictMono (varianceMap X.D) := X.hc.2.2.2.2.1
  have hsymm : StrictMono e.symm := trialClockEquiv_symm_strictMono X.D X.hc

  have hpt : ∀ u ∈ Icc (0:ℝ) (2 * shift X.r s.length),
      ((Path.level (x+u) : Level) : ℝ) = x + u ∧ x + u ∈ Ioo P.J.a P.J.c := by
    intro u hu
    have hz : x + u ∈ Icc x (x + 2 * shift X.r X.d) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hJ, -, -⟩ := hG.supp x hx (x+u) hz
    have h01 : x + u ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [hJ.1, P.J.start], by linarith [hJ.2, P.J.interior, P.J.top.2]⟩
    exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one h01), hJ⟩

  have hσ : ∀ p : Level, x ≤ (p:ℝ) → (p:ℝ) ≤ x + 2 * shift X.r s.length →
      Real.sqrt (replicaVariance X.D p) ≤
        Sides.price s.length (G + 44 + ⌈Real.sqrt P.A⌉₊) * X.r := by
    intro p h1 h2
    have := sg_sigma X hG hx hj (p:ℝ) ⟨h1, h2⟩
    rw [Path.level_self] at this
    exact this.trans (sg_sigma_price _ hr.le _ _ _ (by omega))

  have hoffs : ∀ i, 0 ≤ X.offsets (row s) i ∧
      X.offsets (row s) i ≤ 2 * shift X.r s.length := by
    intro i
    have := sg_stage_range hr.le ((hC.stages (row s) hdep).1 i)
    rwa [hdepth] at this
  have hpast : ∀ i, ((X.past (row s) x i : Level) : ℝ) = x + X.offsets (row s) i := by
    intro i
    exact (hpt _ ⟨(hoffs i).1, (hoffs i).2⟩).1
  have hmarkT : ((X.mark (row s) true x : Level) : ℝ) = x + 2 * shift X.r s.length := by
    have := (hpt (2 * shift X.r s.length) ⟨by linarith, le_rfl⟩).1
    simpa [Sample.mark, sg_offset, translatedMark] using this
  have hmarkF : ((X.mark (row s) false x : Level) : ℝ) = x + shift X.r s.length := by
    have := (hpt (shift X.r s.length) ⟨hh0.le, by linarith⟩).1
    simpa [Sample.mark, sg_offset, translatedMark] using this

  have hdomF := hC.strict (row s) hdep false x hx
  have hdomT := hC.strict (row s) hdep true x hx
  have hpastpair : List.Pairwise (· < ·) (List.ofFn (X.past (row s) x)) :=
    (List.pairwise_append.mp hdomF.1).1
  have hpastF : ∀ p ∈ List.ofFn (X.past (row s) x), p < X.mark (row s) false x := by
    intro p hp
    exact (List.pairwise_append.mp hdomF.1).2.2 p hp _ (List.mem_singleton_self _)
  have hpastpos : ∀ p ∈ List.ofFn (X.past (row s) x), 0 < p := by
    intro p hp
    exact (hdomF.2 p (List.mem_append_left _ hp)).1.1
  have hmarkFpos : 0 < X.mark (row s) false x :=
    (hdomF.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).1.1
  have hmarkT1 : X.mark (row s) true x < 1 :=
    (hdomT.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  let B := jointPast (fun i => varianceMap X.D (X.past (row s) x i))
  have hBfst : B.map Prod.fst = (List.ofFn (X.past (row s) x)).map (varianceMap X.D) := by
    simp [B, jointPast, List.map_ofFn, Function.comp_def]
  have hBpair : List.Pairwise (· < ·) (0 :: B.map Prod.fst) := by
    have h0 : List.Pairwise (· < ·) (0 :: List.ofFn (X.past (row s) x)) :=
      List.pairwise_cons.mpr ⟨hpastpos, hpastpair⟩
    have h1 := List.pairwise_map.mpr (h0.imp (fun hab => hvm hab))
    rw [List.map_cons, X.hc.2.2.2.2.2.1] at h1
    rw [hBfst]; exact h1
  have hS : X.secSpine s x = Placement.comb B := rfl
  have hcut : X.secCut s x = (Placement.comb B).cut 0 := rfl
  obtain ⟨-, hcutge⟩ := sg_comb_cut_ge B 0 hBpair
  have hcutmem := sg_comb_cut_mem B 0
  have h0row : 0 < (row s).length := by simp [row]
  have hmem0 : varianceMap X.D (X.past (row s) x ⟨0, h0row⟩) ∈ B.map Prod.fst := by
    rw [hBfst]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨_, rfl⟩)
  have hcut0 := hcutge _ hmem0
  have hlt : X.mark (row s) false x < X.mark (row s) true x := by
    change ((X.mark (row s) false x : Level) : ℝ) < ((X.mark (row s) true x : Level) : ℝ)
    rw [hmarkF, hmarkT]; linarith
  have hcF : (Placement.comb B).cut 0 < varianceMap X.D (X.mark (row s) false x) := by
    rcases List.mem_cons.mp hcutmem with h | h
    · rw [h, ← X.hc.2.2.2.2.2.1]; exact hvm hmarkFpos
    · rw [hBfst] at h
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
      rw [← hpe]
      exact hvm (hpastF p hp)
  have hcutT : X.secCut s x < X.secPos s x true := by
    rw [hcut]
    exact hcF.trans (hvm hlt)

  have hlow : x ≤ ((e.symm (X.secCut s x) : Level) : ℝ) := by
    have h1 : X.past (row s) x ⟨0, h0row⟩ ≤ e.symm (X.secCut s x) := by
      rw [← hψ (X.past (row s) x ⟨0, h0row⟩), hcut]; exact hsymm.monotone hcut0
    have h2 := hpast ⟨0, h0row⟩
    have h3 := (hoffs ⟨0, h0row⟩).1
    have h4 : ((X.past (row s) x ⟨0, h0row⟩ : Level) : ℝ) ≤ ((e.symm (X.secCut s x) : Level) : ℝ) := h1
    linarith
  have hupT : e.symm (X.secPos s x true) = X.mark (row s) true x := hψ _

  have hpull : ∀ z ∈ Icc (X.secCut s x) (X.secPos s x true),
      x ≤ ((e.symm z : Level) : ℝ) ∧ ((e.symm z : Level) : ℝ) ≤ x + 2 * shift X.r s.length := by
    intro z hz
    have h1 : e.symm (X.secCut s x) ≤ e.symm z := hsymm.monotone hz.1
    have h2 : e.symm z ≤ e.symm (X.secPos s x true) := hsymm.monotone hz.2
    rw [hupT] at h2
    have h1' : ((e.symm (X.secCut s x) : Level) : ℝ) ≤ ((e.symm z : Level) : ℝ) := h1
    have h2' : ((e.symm z : Level) : ℝ) ≤ ((X.mark (row s) true x : Level) : ℝ) := h2
    rw [hmarkT] at h2'
    exact ⟨hlow.trans h1', h2'⟩

  have hlaw : X.secLaw = (freeMeasure X.D).map e.toMeasurableEquiv := by
    unfold Sample.secLaw
    rw [← X.mass.2.2.1]
    unfold imageFreeMeasure
    rw [Homeomorph.toMeasurableEquiv_coe, he]
  have := freeMeasure_finite_reserve X.D
  refine ⟨?strict, ?size, ?bottom, ?order, ?top, ?span, ?old, ?localPair, ?fresh, ?strip⟩
  case strict =>
    rw [hS]; exact sg_comb_strict B 0 hBpair
  case size =>
    rw [hS, sg_comb_size]
    simp [B, jointPast, row]
  case bottom =>
    rw [hcut]; exact hcF
  case order =>
    exact hvm hlt
  case top =>
    unfold Sample.secPos
    rw [← X.hc.2.2.2.2.2.2.1]
    exact hvm hmarkT1
  case span =>
    have hT := sg_vm_near X hG hx hj (x + 2 * shift X.r s.length) ⟨by linarith, le_rfl⟩
    have h0 := sg_vm_near X hG hx hj (x + X.offsets (row s) ⟨0, h0row⟩)
      ⟨by linarith [(hoffs ⟨0, h0row⟩).1], by linarith [(hoffs ⟨0, h0row⟩).2]⟩
    have hTe : X.secPos s x true = varianceMap X.D (Path.level (x + 2 * shift X.r s.length)) := by
      unfold Sample.secPos Sample.mark translatedMark; rw [sg_offset]; rfl
    have h0e : X.past (row s) x ⟨0, h0row⟩ = Path.level (x + X.offsets (row s) ⟨0, h0row⟩) := rfl
    have hc0 : ((varianceMap X.D (X.past (row s) x ⟨0, h0row⟩) : Level) : ℝ) ≤
        ((X.secCut s x : Level) : ℝ) := by rw [hcut]; exact hcut0
    rw [h0e] at hc0
    rw [hTe]
    have hpr := sg_span_price hr.le s.length (G + 44 + ⌈Real.sqrt P.A⌉₊) (by omega)
    have a1 := (abs_le.mp hT).2
    have a2 := (abs_le.mp h0).1
    have := (hoffs ⟨0, h0row⟩).1
    linarith
  case old =>
    intro z hz
    have hz' := sg_comb_forks B z hz
    rw [hBfst] at hz'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    unfold Sample.secSigma
    change Real.sqrt (replicaVariance X.D (e.symm (varianceMap X.D _))) ≤ _
    rw [hψ]
    exact hσ _ (by rw [hpast]; linarith [(hoffs i).1])
      (by rw [hpast]; linarith [(hoffs i).2])
  case localPair =>
    intro z hz
    obtain ⟨h1, h2⟩ := hpull z hz
    exact hσ _ h1 h2
  case fresh =>
    have hcomp : (X.secSigma ∘ e.toMeasurableEquiv) =
        fun q => Real.sqrt (replicaVariance X.D q) := by
      funext q
      simp only [Function.comp, Sample.secSigma, Homeomorph.toMeasurableEquiv_coe]
      rw [e.symm_apply_apply]
    obtain ⟨hint, hle⟩ := physicalVarianceRoot_integral X.D ht (le_refl (freeMeasure X.D))
    have habs : (fun z => |X.secSigma z|) = X.secSigma :=
      funext fun z => abs_of_nonneg (Real.sqrt_nonneg _)
    rw [hlaw]
    refine ⟨?_, ?_⟩
    · rw [integrable_map_equiv, hcomp]; exact hint
    · rw [habs, integral_map_equiv]
      have hcomp' : (fun q => X.secSigma (e.toMeasurableEquiv q)) =
          fun q => Real.sqrt (replicaVariance X.D q) := hcomp
      rw [hcomp']
      refine hle.trans ?_
      have hu : (freeMeasure X.D).real univ ≤ 1 := by
        rw [freeMeasure_real_univ_reserve]; linarith [X.D.floorRange.1]
      have hsu : Real.sqrt ((freeMeasure X.D).real univ) ≤ 1 := Real.sqrt_le_one.mpr hu
      have hb3 : 1 ≤ X.b^3 := one_le_pow₀ X.hb
      have hrb : X.r / X.b^3 ≤ X.r := div_le_self hr.le hb3
      have hrb0 : 0 ≤ X.r / X.b^3 := by positivity
      have hdef : Real.sqrt (defect X.D) ≤ Real.sqrt P.A * X.r := by
        have h1 : Real.sqrt (defect X.D) ≤ Real.sqrt (P.A * (X.r / X.b^3)^2) :=
          Real.sqrt_le_sqrt X.small
        rw [Real.sqrt_mul P.hA.le, Real.sqrt_sq hrb0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hrb (Real.sqrt_nonneg _))
      have hA := sg_fresh_price P.A s.length G
      calc Real.sqrt (defect X.D) * Real.sqrt ((freeMeasure X.D).real univ)
          ≤ Real.sqrt P.A * X.r * 1 :=
            mul_le_mul hdef hsu (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hA hr.le
  case strip =>
    rw [hlaw, Measure.real, MeasurableEquiv.map_apply]
    let a' := e.symm (X.secCut s x)
    let b' := X.mark (row s) true x
    have hsub : (e.toMeasurableEquiv) ⁻¹' Ioo (X.secCut s x) (X.secPos s x true) ⊆ Ioc a' b' := by
      intro q hq
      rw [mem_preimage, Homeomorph.toMeasurableEquiv_coe] at hq
      refine ⟨?_, ?_⟩
      · have := hsymm hq.1
        rwa [e.symm_apply_apply] at this
      · have := hsymm.monotone hq.2.le
        rwa [e.symm_apply_apply, hupT] at this
    have hab : a' ≤ b' := by
      have := hsymm.monotone hcutT.le
      rwa [hupT] at this
    have hmono := measureReal_mono (μ := freeMeasure X.D) hsub
    change (freeMeasure X.D).real _ ≤ _
    refine hmono.trans ?_
    have hI : Ioc a' b' = Iic b' \ Iic a' := by
      ext q; simp only [mem_Ioc, mem_sdiff, mem_Iic, not_le]; tauto
    rw [hI, measureReal_sdiff (μ := freeMeasure X.D) (Iic_subset_Iic.mpr hab) measurableSet_Iic
      (measure_ne_top _ _), sg_free_Iic, sg_free_Iic]
    have ha' : x ≤ (a' : ℝ) := hlow
    have hb' : (b' : ℝ) = x + 2 * shift X.r s.length := hmarkT
    have hxJ := (hpt 0 ⟨le_rfl, by linarith⟩).2
    have hTJ := (hpt (2 * shift X.r s.length) ⟨by linarith, le_rfl⟩).2
    have habR : (a' : ℝ) ≤ (b' : ℝ) := hab
    have hden := hG.density (a' : ℝ) (b' : ℝ) (by linarith [hxJ.1]) habR
      (by rw [hb']; linarith [hTJ.2])
    have hpr := sg_strip_price hr.le s.length G (G + 44 + ⌈Real.sqrt P.A⌉₊) (by omega)
    have h2 : (2:ℝ)^G * ((b':ℝ) - a') ≤ (2:ℝ)^G * (2 * shift X.r s.length) :=
      mul_le_mul_of_nonneg_left (by rw [hb']; linarith) (by positivity)
    linarith

end SKSharp.Lower.Proofs
