module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open SKSharp SKSharp.Low MeasureTheory Set
open SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

private theorem fits_mono {r η : ℝ} {d d' : ℕ} (hd : d ≤ d')
    (h : Sides.Fits r d' η) : Sides.Fits r d η :=
  ⟨h.1, fun i hi => h.2 i (hi.trans hd)⟩

private theorem stage_bounds {r u W : ℝ} {d d' : ℕ} (hr : 0 ≤ r) (hd : d ≤ d')
    (h : Sides.Stage r d u W) : 0 ≤ u ∧ u ≤ 2 * LowerFork.shift r d' := by
  rcases h with ⟨rfl, _⟩ | ⟨i, hi, hu, _⟩
  · have := LowerFork.shift_nonneg hr d'
    exact ⟨le_rfl, by linarith⟩
  · have hm := LowerFork.shift_mono_public hr (hi.trans hd)
    exact ⟨hu.1, by linarith [hu.2]⟩

private theorem mark_val {P : Parameters} {g : ℕ} (X : Sample P) (hG : X.Geo g) (hC : X.Charts)
    (w : History.Word) (hw : depth w ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region) :
    (X.mark w e x : ℝ) = x + X.offset w e ∧
      0 ≤ X.offset w e ∧ X.offset w e ≤ 2 * LowerFork.shift X.r X.d := by
  have hst : Sides.Stage X.r (depth w) (X.offset w e) (X.width w) := (hC.stages w hw).2 e
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  have hη : 0 < P.η := by linarith [hG.fits.1, hr]
  have hfit : Sides.Fits X.r (depth w) P.η := fits_mono hw hG.fits
  have hs := hst.support hr hη hfit hx
  have hI : x + X.offset w e ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hs
  have hb := stage_bounds hr.le hw hst
  exact ⟨LowerFork.translatedMark_val hI, hb.1, hb.2⟩

public theorem GrowthContinuation : SKSharp.Low.GrowthContinuationStatement := by
  intro hS hR P g h X hG hC hM s hs e x hx v hv
  dsimp only
  have hn2 : 2 ≤ X.D.N := by have := X.hn; rw [X.hN]; omega
  have hNeq : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hdes : depth (e :: s) ≤ X.d := by unfold depth; simp only [List.length_cons]; omega
  have hds : depth s ≤ X.d := by unfold depth; omega
  have hdep : depth (e :: s) = s.length := by unfold depth; simp only [List.length_cons]; omega

  have hvs := mark_val X hG hC s hds e x hx
  have hvf := mark_val X hG hC (e :: s) hdes false x hx

  obtain ⟨hpf, hmf⟩ := hC.strict (e :: s) hdes false x hx
  obtain ⟨_, hms⟩ := hC.strict s hds e x hx
  have hpf' : (List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x]).Pairwise (· < ·) := hpf
  have hmf' : ∀ p ∈ List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x],
      p ∈ Ioo 0 1 ∩ freeSupport X.D := hmf
  have hmem_s : ∀ p ∈ List.ofFn (X.past s x) ++ [X.mark s e x],
      p ∈ Ioo 0 1 ∩ freeSupport X.D := hms
  have hps : (List.ofFn (X.past (e :: s) x)).Pairwise (· < ·) :=
    (List.pairwise_append.mp hpf').1
  have hlast : X.past (e :: s) x (Fin.last s.length) = X.mark s e x := by
    simp [Sample.past, Sample.mark, Sample.offsets]
  have hle : ∀ i : Fin (s.length + 1), X.past (e :: s) x i ≤ X.mark s e x := by
    intro i
    by_cases hi : i = Fin.last s.length
    · subst hi; rw [hlast]
    · have hlt : i < Fin.last s.length := lt_of_le_of_ne (Fin.le_last i) hi
      rw [← hlast]
      exact le_of_lt (List.pairwise_ofFn.mp hps hlt)
  have hvlt : X.mark s e x < v := hv.1
  have hvle : v ≤ X.mark (e :: s) false x := hv.2
  have hmark_s := hmem_s _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hmark_f := hmf' _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hvpos : v ∈ Ioo 0 1 := ⟨lt_trans hmark_s.1.1 hvlt, lt_of_le_of_lt hvle hmark_f.1.2⟩
  have hvR1 : (X.mark s e x : ℝ) < (v : ℝ) := Subtype.coe_lt_coe.mpr hvlt
  have hvR2 : (v : ℝ) ≤ (X.mark (e :: s) false x : ℝ) := Subtype.coe_le_coe.mpr hvle
  have hzmem : (v : ℝ) ∈ Icc x (x + 2 * LowerFork.shift X.r X.d) :=
    ⟨by linarith [hvs.1, hvs.2.1, hvR1], by linarith [hvf.1, hvf.2.2, hvR2]⟩
  have hvfree : v ∈ freeSupport X.D := by
    have h1 := (hG.supp x hx (v : ℝ) hzmem).2.1
    rwa [SKSharp.Path.level_self] at h1
  have hvmem : v ∈ Ioo 0 1 ∩ freeSupport X.D := ⟨hvpos, hvfree⟩
  have hpv : (List.ofFn (X.past (e :: s) x) ++ [v]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hps, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rw [List.mem_singleton.mp hb]
    exact lt_of_le_of_lt (hle i) hvlt
  have hdomv : (X.past (e :: s) x, v) ∈ SKSharp.jointDomain X.D (e :: s).length (· < ·) := by
    refine ⟨hpv, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hmf' p (List.mem_append_left _ hp)
    · rw [List.mem_singleton.mp hp]; exact hvmem
  have hdomv_le : (X.past (e :: s) x, v) ∈ SKSharp.jointDomain X.D (e :: s).length (· ≤ ·) :=
    ⟨hpv.imp (fun h => h.le), hdomv.2⟩
  have hdomf_le : (X.past (e :: s) x, X.mark (e :: s) false x) ∈
      SKSharp.jointDomain X.D (e :: s).length (· ≤ ·) :=
    ⟨hpf'.imp (fun h => h.le), hmf'⟩

  have hExp := hS X.D (X.n - 1) (by have := X.hn; omega) hNeq X.ht X.hc X.mass
    (e :: s).length 3 (Finset.range 4) (by norm_num) (by simp)
    (X.past (e :: s) x, v) hdomv (fun _ => 0) (X.atSize (X.n - 1 + 1) (e :: s) x)
    (X.test (e :: s) x) (hC.cast (e :: s) x).1 (hC.cast (e :: s) x).2 (hC.ignore (e :: s) x)

  have hignG : SKSharp.Heat.Sites.IgnoresMovingPair (D := X.D)
      (fun w => |X.test (e :: s) x w|) (none, false) (none, true) :=
    fun z z' hz => congrArg abs (hC.ignore (e :: s) x z z' hz)
  have hEq : jointExpect X.D X.ht.1 (jointTree (X.past (e :: s) x, v))
      (fun w => |X.test (e :: s) x w|) =
      jointExpect X.D X.ht.1 (jointTree (X.past (e :: s) x, X.mark (e :: s) false x))
        (fun w => |X.test (e :: s) x w|) :=
    ((hR X.D X.ht hn2 X.hc X.mass (e :: s).length (X.past (e :: s) x, v) hdomv_le
      (fun w => |X.test (e :: s) x w|) hignG).2.1).trans
    (hR X.D X.ht hn2 X.hc X.mass (e :: s).length (X.past (e :: s) x, X.mark (e :: s) false x)
      hdomf_le (fun w => |X.test (e :: s) x w|) hignG).2.1.symm

  have hmom := hM.high (e :: s) hdes false x hx 1 le_rfl (by norm_num)
  simp only [pow_one, hdep] at hmom
  refine ⟨hExp.1, hExp.2.2.1, ?_⟩
  exact hEq.trans_le hmom

end SKSharp.Lower.Proofs
