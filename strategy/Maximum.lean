module
public import Direction

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper
open scoped Topology InnerProductSpace

namespace SKSharp.Path
noncomputable section

section Dense

variable {I Ω : Type*} [TopologicalSpace I] [TopologicalSpace.SeparableSpace I]
  [Nonempty I] [CompactSpace I] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : I → Ω → ℝ}

def peak (F : I → Ω → ℝ) (ω : Ω) := ⨆ i, F i ω

omit [MeasurableSpace Ω] in
theorem peakApprox (hc : ∀ ω, Continuous (fun i => F i ω)) :
    Tendsto (fun n : ℕ => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun i => F (TopologicalSpace.denseSeq I i))) atTop (𝓝 (peak F)) := by
  let d := TopologicalSpace.denseSeq I
  rw [tendsto_pi_nhds]
  intro ω
  let M := fun n : ℕ => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
    (fun i => F (d i) ω)
  have hu := (isCompact_range (hc ω)).bddAbove
  have hm : Monotone M :=
    fun _ _ h => Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right h 1)) _
  have hl (i : ℕ) : M i ≤ peak F ω :=
    Finset.sup'_le _ _ fun j _ => le_ciSup hu (d j)
  have hb : BddAbove (range M) := ⟨peak F ω,forall_mem_range.mpr hl⟩
  have he : (⨆ i, M i) = peak F ω := by
    refine le_antisymm (ciSup_le hl) (ciSup_le fun x => ?_)
    refine (TopologicalSpace.denseRange_denseSeq I).induction_on
      (p := fun j => F j ω ≤ ⨆ i, M i) x (isClosed_le (hc ω) continuous_const) ?_
    intro i
    exact le_trans (show F (d i) ω ≤ M i from
      Finset.le_sup' (fun j => F (d j) ω) (Finset.mem_range.mpr (Nat.lt_succ_self i)))
      (le_ciSup hb i)
  simp only [Finset.sup'_apply]
  rw [← he]
  exact tendsto_atTop_ciSup hm hb

theorem peakMeas (hc : ∀ ω, Continuous (fun i => F i ω)) (hm : ∀ i, Measurable (F i)) :
    Measurable (peak F) :=
  measurable_of_tendsto_metrizable
    (fun _ => Finset.measurable_sup' _ (fun _ _ => hm _)) (peakApprox hc)

theorem peakIntegral (hc : ∀ ω, Continuous (fun i => F i ω)) (hm : ∀ i, Measurable (F i))
    {U C : ℝ} (hb : ∀ ω i, |F i ω| ≤ U) (k : ℕ)
    (hp : ∀ (s : Finset I) (hs : s.Nonempty), (∫ ω, (s.sup' hs F ω)^k ∂P) ≤ C) :
    (∫ ω, (peak F ω)^k ∂P) ≤ C := by
  classical
  let d := TopologicalSpace.denseSeq I
  let A := fun n : ℕ => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
    (fun i => F (d i))
  have hA (n : ℕ) : Measurable (A n) := Finset.measurable_sup' _ fun _ _ => hm _
  have hB (n : ℕ) : ∀ᵐ ω ∂P, ‖A n ω ^ k‖ ≤ U ^ k := by
    filter_upwards with ω
    rw [norm_pow,Real.norm_eq_abs]
    unfold A
    rw [Finset.sup'_apply]
    obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n))
      (fun i => F (d i) ω)
    rw [h]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω _) _
  have hlim := tendsto_pi_nhds.mp (peakApprox hc)
  have ht := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => (A n ω)^k) (f := fun ω => (peak F ω)^k) (fun _ => U^k)
    (fun n => ((hA n).pow_const k).aestronglyMeasurable) (integrable_const _) hB
    (.of_forall fun ω => (hlim ω).pow k)
  refine le_of_tendsto' ht fun n => ?_
  have he : A n = ((Finset.range (n+1)).image d).sup'
      (Finset.nonempty_range_add_one.image d) F := by
    rw [Finset.sup'_image]
    rfl
  rw [he]
  exact hp _ _

end Dense

theorem ordered {a b : Level} (hab : a ≤ b) (s : Finset (Icc a b)) :
    ∃ (q : ℕ → Level) (n : ℕ), Monotone q ∧ q 0 = a ∧ q n = b ∧
      ∀ i ∈ s, ∃ j ≤ n, q j = i.val := by
  classical
  let S : Finset Level := insert a (insert b (s.image Subtype.val))
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hs (z : S) : z.val ∈ Icc a b := by
    have h := z.property
    simp only [S,Finset.mem_insert,Finset.mem_image] at h
    rcases h with h|h|⟨u,_,hu⟩
    · rw [h]; exact ⟨le_rfl,hab⟩
    · rw [h]; exact ⟨hab,le_rfl⟩
    rw [← hu]
    exact u.property
  let n := S.card - 1
  have hc : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
  let f := S.orderIsoOfFin (show S.card = n+1 by unfold n; omega)
  let u : ℕ → Fin (n+1) := fun i => ⟨min i n,by omega⟩
  let q : ℕ → Level := fun i => (f (u i)).val
  have hm : Monotone q :=
    fun i j h => show f (u i) ≤ f (u j) from f.monotone (show min i n ≤ min j n from
      min_le_min_right _ h)
  have hq (x : Level) (hx : x ∈ S) : ∃ j ≤ n, q j = x := by
    obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
    have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have he : u i.val = i := Fin.ext (min_eq_left h)
    exact ⟨i.val,h,by simp only [q,he,hi]⟩
  obtain ⟨j,_,hj⟩ := hq _ ha
  obtain ⟨l,hl,hl'⟩ := hq _ hb
  refine ⟨q,n,hm,le_antisymm ((hm (Nat.zero_le j)).trans_eq hj) (hs (f (u 0))).1,
    le_antisymm (hs (f (u n))).2 (hl'.ge.trans (hm hl)),?_⟩
  intro i hi
  exact hq _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ hi)))

variable {D : Trial} {a b t : Level}

theorem xCont (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (ω : Point D) :
    Continuous (fun z => x D z ω) :=
  (continuous_const (y := (Real.sqrt D.N)⁻¹)).smul ((native.spin.2.1 D hN ht).1 ω)

theorem xMeas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z : Level) : Measurable (x D z) := by
  obtain ⟨F,_,hm⟩ := martingale hN ht
  exact ((hm.stronglyMeasurable z).mono (F.le z)).measurable

theorem residualMeas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z : Level) :
    Measurable (residual D z) := by
  have h : Measurable (fun z : Point D => (show Sample D from z)) :=
    fun _ h => h.nullMeasurableSet
  exact ((measurable_of_finite (fun σ : Configuration D.N =>
    (Real.sqrt D.N)⁻¹ • spinVector σ)).comp (measurable_snd.comp h)).sub (xMeas hN ht _)

def disp (D : Trial) (a b : Level) (ω : Point D) :=
  ⨆ i : Icc a b, ‖x D i.val ω - x D a ω‖^2

theorem dispMeas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) :
    Measurable (disp D a b) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  let F := fun (z : Icc a b) (ω : Point D) => ‖x D z.val ω - x D a ω‖^2
  exact peakMeas (F := F) (fun ω =>
    (((xCont hN ht ω).comp continuous_subtype_val).sub continuous_const).norm.pow 2)
    (fun _ => ((xMeas hN ht _).sub (xMeas hN ht _)).norm.pow_const 2)

theorem leDisp (D : Trial) (ω : Point D) (i : Icc a b) :
    ‖x D i.val ω - x D a ω‖^2 ≤ disp D a b ω := by
  refine le_ciSup (f := fun z : Icc a b => ‖x D z.val ω - x D a ω‖^2)
    ⟨4,forall_mem_range.mpr fun z => ?_⟩ i
  have hn : ‖x D z.val ω - x D a ω‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [meanNorm D z.val ω,meanNorm D a ω])
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by norm_num)

theorem maximal (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (hbt : b < t)
    {W : ℝ} (hw : W ∈ Ioc (0:ℝ) 1) :
    ∃ U : Point D → ℝ, Measurable U ∧
      (∀ ω, U ω ∈ Icc (0:ℝ) 8) ∧
      (∀ ω, ∀ q ∈ Icc a b,
        2*|⟪x D q ω-x D a ω,residual D t ω⟫_ℝ| ≤ 4*W + disp D a b ω + U ω) ∧
      ∀ k : ℕ, 2 ≤ k →
        (∫ ω, U ω ^ k ∂law D) ≤ (4320*k/(elapsedClock D b t*W))^k := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  let F := fun (q : Icc a b) (ω : Point D) =>
    max (2*|⟪x D q.val ω - x D a ω,residual D t ω⟫_ℝ| - 4*W - disp D a b ω) 0
  have hc (ω) : Continuous (fun q => F q ω) := by
    have h : Continuous (fun q : Icc a b => x D q.val ω) :=
      (xCont hN ht ω).comp continuous_subtype_val
    unfold F
    fun_prop
  have hm (q) : Measurable (F q) := by
    have h : Measurable (fun ω =>
        ⟪x D q.val ω - x D a ω,residual D t ω⟫_ℝ) :=
      ((xMeas hN ht _).sub (xMeas hN ht _)).inner (𝕜 := ℝ) (residualMeas hN ht _)
    exact (((measurable_const.mul h.abs).sub measurable_const).sub
      (dispMeas hN ht hab)).max measurable_const
  have hF (ω) (q) : F q ω ∈ Icc (0:ℝ) 8 := by
    have h : ‖x D q.val ω - x D a ω‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith only [meanNorm D q.val ω,meanNorm D a ω])
    have hd : 0 ≤ disp D a b ω := (sq_nonneg _).trans (leDisp D ω q)
    have hu := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h (residualNorm D t ω) (norm_nonneg _) (by norm_num))
    exact ⟨le_max_right _ _,max_le (by linarith only [hu,hd,hw.1]) (by norm_num)⟩
  have hU (ω) (q) : F q ω ≤ peak F ω := le_ciSup (isCompact_range (hc ω)).bddAbove q
  refine ⟨peak F,peakMeas hc hm,fun ω =>
    ⟨(hF ω ⟨a,le_rfl,hab⟩).1.trans (hU _ _),ciSup_le fun q => (hF ω q).2⟩,?_,?_⟩
  · intro ω q hq
    have h := (le_max_left _ _).trans (hU ω ⟨q,hq⟩)
    linarith only [h]
  intro k hk
  refine peakIntegral hc hm (U := 8)
    (fun ω q => by rw [abs_of_nonneg (hF ω q).1]; exact (hF ω q).2) k ?_
  intro s hs
  obtain ⟨q,n,hq,ha,hb,hall⟩ := ordered hab s
  have he (ω : Point D) : ∃ j ≤ n, s.sup' hs F ω =
      max (2*|⟪x D (q j) ω-x D a ω,residual D t ω⟫_ℝ| - 4*W-disp D a b ω) 0 := by
    rw [Finset.sup'_apply]
    obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup' hs (fun i => F i ω)
    obtain ⟨j,hj,hji⟩ := hall i hi
    exact ⟨j,hj,by rw [h,hji]⟩
  choose u hu hu' using he
  have hd : ∀ᵐ ω ∂law D, ∀ j ≤ n, ‖x D (q j) ω-x D (q 0) ω‖^2 ≤ disp D a b ω := by
    filter_upwards with ω j hj
    rw [ha]
    exact leDisp D ω ⟨q j,ha.ge.trans (hq (Nat.zero_le _)),(hq hj).trans_eq hb⟩
  have hp := pathBound hN ht hq hk (hb.trans_lt hbt) hw _ hd u (.of_forall hu)
  rw [ha,hb] at hp
  simp_rw [hu']
  exact hp

end
end SKSharp.Path
