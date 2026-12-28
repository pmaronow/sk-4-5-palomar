module
public import KScalarWindowOmit
public import KScalarPairMarginal
public import KCompactRunLinear
public import SitesLinear

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical

namespace SKSharp.Heat.Sites.Admissible
noncomputable section

variable {X : Type} {f g : CompactTree X → ℝ}

theorem scalar_sub (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun U => f U-g U) where
  meas S := (hf.meas S).sub (hg.meas S)
  bdd := by
    obtain ⟨A,hA,hAb⟩ := hf.bdd
    obtain ⟨B,hB,hBb⟩ := hg.bdd
    exact ⟨A+B,add_nonneg hA hB,fun U => (norm_sub_le _ _).trans (add_le_add (hAb U) (hBb U))⟩

theorem scalar_mul (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun U => f U*g U) where
  meas S := (hf.meas S).mul (hg.meas S)
  bdd := by
    obtain ⟨A,hA,hAb⟩ := hf.bdd
    obtain ⟨B,hB,hBb⟩ := hg.bdd
    refine ⟨A*B,mul_nonneg hA hB,?_⟩
    intro U
    rw [norm_mul]
    exact mul_le_mul (hAb U) (hBb U) (norm_nonneg _) hA

theorem scalar_const (c : ℝ) : Admissible (fun _ : CompactTree X => c) where
  meas _ := measurable_const
  bdd := ⟨‖c‖,norm_nonneg _,fun _ => le_rfl⟩

theorem scalar_treeMeasurable (hf : Admissible f) :
    TreeTestMeasurable (fun _ : Unit => f) :=
  fun S => (hf.meas S).comp measurable_snd

theorem scalar_retained (hf : Admissible f) (q : ClockLevel) (x y : X) :
    Admissible (SKSharp.Scalar.retainedSplitTest q x y f) where
  meas := (SKSharp.Scalar.retainedSplitTest_treeMeasurable hf.scalar_treeMeasurable q x y).static
  bdd := by
    obtain ⟨A,hA,hAb⟩ := hf.bdd
    refine ⟨A,hA,fun U => ?_⟩
    unfold SKSharp.Scalar.retainedSplitTest
    split_ifs
    · exact hAb U
    · simpa only [norm_zero] using hA

end
end SKSharp.Heat.Sites.Admissible

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem admissible_maskedScalarTree (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) (v : ℝ) : Sites.Admissible (fun U => maskedScalarTree β μ a keep U v) where
  meas S := ((maskedScalarTree_borel β μ a keep) S).comp (measurable_const.prodMk measurable_id)
  bdd := ⟨1,zero_le_one,fun U => (scalarTreeValue_control β μ (selectTreeMarks keep U) a).2 v⟩

set_option maxHeartbeats 2200000 in

theorem scalarWindow_cumulant_reduction (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (lower l q u : ClockLevel) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (kA kB : X → Bool) (hxA : kA x = false) (hyA : kA y = false)
    (hxB : kB x = false) (hyB : kB y = false) :
    let m (keep : X → Bool) (U : CompactTree X) := maskedScalarTree β μ 0 keep U 0
    let kC := keepPair x y
    let kAB (z : X) := kA z || kB z
    let kAC (z : X) := kA z || kC z
    let kBC (z : X) := kB z || kC z
    let kABC (z : X) := kAB z || kC z
    let G (f : CompactTree X → ℝ) :=
      T.run (nativeScalarWeights μ s) lower [x,y] (retainedSplitTest q x y f)
    G (fun U => m kABC U-m kA U*m kBC U-m kB U*m kAC U-m kAB U*m kC U-
      (-2)*(m kA U*m kB U*m kC U)) =
      G (m kABC)-m kA T*G (m kBC)-m kB T*G (m kAC) := by
  dsimp only
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let m (keep : X → Bool) (U : CompactTree X) := maskedScalarTree β μ 0 keep U 0
  let kC := keepPair x y
  let kAB (z : X) := kA z || kB z
  let kAC (z : X) := kA z || kC z
  let kBC (z : X) := kB z || kC z
  let kABC (z : X) := kAB z || kC z
  let G (f : CompactTree X → ℝ) := T.run w lower [x,y] (retainedSplitTest q x y f)
  change G (fun U => m kABC U-m kA U*m kBC U-m kB U*m kAC U-m kAB U*m kC U-
      (-2)*(m kA U*m kB U*m kC U)) =
    G (m kABC)-m kA T*G (m kBC)-m kB T*G (m kAC)
  have hAd (k : X → Bool) : Sites.Admissible (m k) := admissible_maskedScalarTree β μ 0 k 0
  have hSub (f g : CompactTree X → ℝ) (hf : Sites.Admissible f) (hg : Sites.Admissible g) :
      G (fun U => f U-g U) = G f-G g := by
    obtain ⟨A,hA,hAb⟩ := (hf.scalar_retained q x y).bdd
    obtain ⟨B,_,hBb⟩ := (hg.scalar_retained q x y).bdd
    have he (U : CompactTree X) :
        retainedSplitTest q x y (fun V => f V-g V) U =
          retainedSplitTest q x y f U-retainedSplitTest q x y g U := by
      unfold retainedSplitTest
      split_ifs <;> simp
    unfold G
    rw [funext he]
    exact T.run_static_sub w (nativeScalarWeights_bounded μ s hs) hA
      (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) lower [x,y] _ _
      (hf.scalar_retained q x y).scalar_treeMeasurable (hg.scalar_retained q x y).scalar_treeMeasurable hAb hBb
  have hScale (c : ℝ) (f : CompactTree X → ℝ) : G (fun U => c*f U) = c*G f := by
    unfold G
    rw [← CompactTree.run_mulConst]
    congr 1
    funext U
    unfold retainedSplitTest
    split_ifs <;> simp
  have hZero (k : X → Bool) (h : k x = false) : G (m k) = 0 :=
    scalarWindow_retained_omitted β hβ μ s hs hμ k 0 lower l q u bot_le hq hGap
      T (Deletion.from_strict ho) ho hTq x y hxy hx hy (Or.inl h) 0
  have hFreeze (k : X → Bool) (hKx : k x = false) (hKy : k y = false) (f : CompactTree X → ℝ) :
      G (fun U => m k U*f U) = m k T*G f := by
    rw [← hScale]
    apply T.run_congr_ignoredTrim w lower [x,y] ho (fun z => k z = true)
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> simp [hKx,hKy]
    · intro U hU htrim
      have he : m k U = m k T := by
        unfold m
        rw [maskedScalarTree_trim β hβ μ k 0 U (Deletion.from_strict hU),
          maskedScalarTree_trim β hβ μ k 0 T (Deletion.from_strict ho),htrim]
      unfold retainedSplitTest
      dsimp only
      rw [he]
  have hMarginal (f : CompactTree X → ℝ) :
      G (fun U => f U*m kC U) = Gamma β μ q*G f := by
    rw [← hScale]
    apply T.run_congr_support w ∅ measure_empty lower [x,y] ho
    intro U hU
    unfold retainedSplitTest
    split_ifs with hsep
    · have he : U.labels = x ::ₘ y ::ₘ T.labels := by
        have hL : U.labels = (x ::ₘ y ::ₘ 0)+T.labels := hU.2.2.1
        simpa only [Multiset.cons_add,zero_add] using hL
      have hUn : U.labels.Nodup := by rw [he]; simp [hxy,hx,hy,hd]
      have hM := maskedScalarTree_pair_gamma β hβ μ U hU.1 hUn hxy
        (by simp [he]) (by simp [he]) hsep.1
      dsimp only
      rw [show m kC U = Gamma β μ q from hM.trans (congrArg (fun r : ClockLevel => Gamma β μ r) hsep.2)]
      exact mul_comm _ _
    · rfl
  have hZAB : G (m kAB) = 0 := hZero kAB (by simp [kAB,hxA,hxB])
  let f₁ (U : CompactTree X) := m kA U*m kBC U
  let f₂ (U : CompactTree X) := m kB U*m kAC U
  let f₃ (U : CompactTree X) := m kAB U*m kC U
  let f₄ (U : CompactTree X) := (-2)*(m kA U*m kB U*m kC U)
  have h₁ : Sites.Admissible f₁ := (hAd _).scalar_mul (hAd _)
  have h₂ : Sites.Admissible f₂ := (hAd _).scalar_mul (hAd _)
  have h₃ : Sites.Admissible f₃ := (hAd _).scalar_mul (hAd _)
  have h₄ : Sites.Admissible f₄ := (Sites.Admissible.scalar_const _).scalar_mul
    (((hAd kA).scalar_mul (hAd kB)).scalar_mul (hAd kC))
  change G (fun U => m kABC U-f₁ U-f₂ U-f₃ U-f₄ U) = _
  rw [hSub _ _ ((((hAd kABC).scalar_sub h₁).scalar_sub h₂).scalar_sub h₃) h₄,
    hSub _ _ (((hAd kABC).scalar_sub h₁).scalar_sub h₂) h₃,
    hSub _ _ ((hAd kABC).scalar_sub h₁) h₂,hSub _ _ (hAd kABC) h₁]
  have h₁' : G f₁ = m kA T*G (m kBC) := hFreeze kA hxA hyA _
  have h₂' : G f₂ = m kB T*G (m kAC) := hFreeze kB hxB hyB _
  have h₃' : G f₃ = 0 := by
    unfold f₃
    rw [hMarginal,hZAB,mul_zero]
  have h₄' : G f₄ = 0 := by
    unfold f₄
    rw [hScale,hMarginal,hFreeze kA hxA hyA,hZero kB hxB]
    ring
  rw [h₁',h₂',h₃',h₄',sub_zero,sub_zero]

end
end SKSharp.Scalar
