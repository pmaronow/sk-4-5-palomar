module
public import ShortMixedScalarPerm
public import ShortMixedDoubleGate
public import ShortMixedScalarOmit

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open CompactShape SKSharp.Heat.Sites

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem DoubleRetainedFresh.swapped {o p x y z t : X} (h : DoubleRetainedFresh o p x y z t) :
    DoubleRetainedFresh o p z t x y where
  xy := h.zt
  xo := (h.second o (by simp)).1
  xp := (h.second p (by simp)).1
  yo := (h.second o (by simp)).2
  yp := (h.second p (by simp)).2
  zt := h.xy
  second c hc := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact ⟨h.xo,h.yo⟩
    · exact ⟨h.xp,h.yp⟩
    · exact ⟨(h.second x (by simp)).1.symm,(h.second y (by simp)).1.symm⟩
    · exact ⟨(h.second x (by simp)).2.symm,(h.second y (by simp)).2.symm⟩

theorem DoubleRetainedFresh.six_nodup {o p x y z t : X} (hop : o≠p) (h : DoubleRetainedFresh o p x y z t)
    (q : ClockLevel) : ((↑([x,y,z,t] : List X) : Multiset X)+(scalarPairTree o p q).labels).Nodup := by
  have hxz := (h.second x (by simp)).1.symm
  have hxt := (h.second x (by simp)).2.symm
  have hyz := (h.second y (by simp)).1.symm
  have hyt := (h.second y (by simp)).2.symm
  have hzo := (h.second o (by simp)).1
  have hzp := (h.second p (by simp)).1
  have hto := (h.second o (by simp)).2
  have htp := (h.second p (by simp)).2
  have hL : (scalarPairTree o p q).labels = (↑([o,p] : List X) : Multiset X) := by
    simp only [scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,
      Multiset.add_zero]
    rfl
  rw [hL,Multiset.coe_add,Multiset.coe_nodup]
  simp [hop,h.xy,h.xo,h.xp,h.yo,h.yp,h.zt,hxz,hxt,hyz,hyt,hzo,hzp,hto,htp]

theorem hardClockGate_nonzero (q : ClockLevel) (x y : X) (T : CompactTree X)
    (h : clockGateFactor (hardClockGate q) (x,y,true) T ≠ 0) :
    ¬T.shareLeaf x y ∧ T.sharedLevel x y=q := by
  by_cases hs : T.shareLeaf x y
  · exact False.elim (h (by simp [clockGateFactor,hs]))
  · refine ⟨hs,?_⟩
    by_contra hl
    exact h (by simp [clockGateFactor,hardClockGate,hs,hl])

theorem retainedDoubleRun_sub (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (q : ClockLevel) (o p x y z t : X) (h : DoubleRetainedFresh o p x y z t)
    {F G : CompactTree X → ℝ} (hF : Admissible F) (hG : Admissible G) :
    retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t (fun U => F U-G U) =
      retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t F -
      retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t G := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let gs : List (ClockGate X) := [(x,y,true),(z,t,true)]
  have h₁ := pairClockGate_admissible q gs hF
  have h₂ := pairClockGate_admissible q gs hG
  obtain ⟨A,hA,ha⟩ := h₁.bdd
  obtain ⟨B,_,hb⟩ := h₂.bdd
  change retainedDoubleRun w 0 q o p x y z t (fun U => F U-G U) =
    retainedDoubleRun w 0 q o p x y z t F - retainedDoubleRun w 0 q o p x y z t G
  simp only [retainedDoubleRun_eq_gated w 0 q o p x y z t h,mul_sub]
  exact (scalarPairTree o p q).run_static_sub w (nativeScalarWeights_bounded μ s hs) hA
    (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) 0 [x,y,z,t] _ _
    h₁.scalar_treeMeasurable h₂.scalar_treeMeasurable ha hb

theorem retainedDoubleRun_scale (w : CompactWeights) (q : ClockLevel) (o p x y z t : X)
    (h : DoubleRetainedFresh o p x y z t) (a : ℝ) (F : CompactTree X → ℝ) :
    retainedDoubleRun w 0 q o p x y z t (fun U => a*F U) =
      a*retainedDoubleRun w 0 q o p x y z t F := by
  simp only [retainedDoubleRun_eq_gated w 0 q o p x y z t h]
  rw [← Sites.run_mul]
  congr 1
  funext U
  ring

theorem retainedDoubleRun_disconnected_coefficients (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (q : ClockLevel) (o p x y z t : X) (hop : o≠p) (h : DoubleRetainedFresh o p x y z t) :
    let w := nativeScalarWeights μ s
    let m := scalarSelected (X := X) β μ
    let kA := keepPair o p
    let kB := keepPair x y
    let kC := keepPair z t
    let f (U : CompactTree X) :=
      m (fun z => (kA z || kB z) || kC z) U -
      (Gamma β μ q)*m (fun z => kB z || kC z) U -
      (Gamma β μ q)*m (fun z => kA z || kC z) U -
      (Gamma β μ q)*m (fun z => kA z || kB z) U + 2*(Gamma β μ q)^3
    retainedDoubleRun w 0 q o p x y z t (scalarThreeConnected β μ kA kB kC) =
      retainedDoubleRun w 0 q o p x y z t f := by
  intro w m kA kB kC f
  simp only [retainedDoubleRun_eq_gated w 0 q o p x y z t h]
  let T := scalarPairTree o p q
  let keep (u : X) := u=o ∨ u=p
  have ho : T.orderedForks := by simp [T,scalarPairTree,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]
  have hTrim : T.trimKeep keep=some T := by
    simp [T,scalarPairTree,CompactTree.trimKeep,CompactForest.trimKeep,CompactTree.twig,keep]
  refine run_congr (keep := keep) w (xs := [x,y,z,t]) ?_ 0 T ho _ _ ?_
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact fun he => he.elim h.xo h.xp
    · exact fun he => he.elim h.yo h.yp
    · exact fun he => he.elim (h.second o (by simp)).1 (h.second p (by simp)).1
    · exact fun he => he.elim (h.second o (by simp)).2 (h.second p (by simp)).2
  · intro U huo hTr hL
    let gs : List (ClockGate X) := [(x,y,true),(z,t,true)]
    have hN := hL.symm ▸ h.six_nodup hop q
    have hmem (u : X) (hu : u ∈ [x,y,z,t,o,p]) : u ∈ U.labels := by
      rw [hL]
      simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels] at hu ⊢
      tauto
    by_cases hZero : clockGateProduct (hardClockGate q) gs U=0
    · change clockGateProduct (hardClockGate q) gs U * _ = clockGateProduct (hardClockGate q) gs U*f U
      rw [hZero,zero_mul,zero_mul]
    · have h₁ : clockGateFactor (hardClockGate q) (x,y,true) U≠0 := by
        intro h'
        apply hZero
        simp [gs,clockGateProduct,h']
      have h₂ : clockGateFactor (hardClockGate q) (z,t,true) U≠0 := by
        intro h'
        apply hZero
        simp [gs,clockGateProduct,h']
      obtain ⟨hbx,hbl⟩ := hardClockGate_nonzero q x y U h₁
      obtain ⟨hcx,hcl⟩ := hardClockGate_nonzero q z t U h₂
      have hmemO := hmem o (by simp)
      have hmemP := hmem p (by simp)
      have hOld := U.trim_pair_geometry keep T huo (Or.inl rfl) (Or.inr rfl)
        (Multiset.count_eq_one_of_mem hN hmemO) (Multiset.count_eq_one_of_mem hN hmemP) (hTr.trans hTrim)
      have hs : ¬U.shareLeaf o p := by
        rw [hOld.1]
        simp [T,scalarPairTree,CompactTree.twig,CompactTree.shareLeaf,CompactTree.shareLeafForest,hop,hop.symm]
      have hLev : U.sharedLevel o p=q := by
        rw [hOld.2]
        simp [T,scalarPairTree,CompactTree.twig,CompactTree.sharedLevel,
          CompactTree.sharedLevelForest,CompactTree.labels,hop,hop.symm]
      have hA : m kA U=Gamma β μ q :=
        (maskedScalarTree_pair_gamma β hβ μ U huo hN hop hmemO hmemP hs).trans
          (congrArg (fun r : ClockLevel => Gamma β μ r) hLev)
      have hB : m kB U=Gamma β μ q :=
        (maskedScalarTree_pair_gamma β hβ μ U huo hN h.xy (hmem x (by simp)) (hmem y (by simp)) hbx).trans
          (congrArg (fun r : ClockLevel => Gamma β μ r) hbl)
      have hC : m kC U=Gamma β μ q :=
        (maskedScalarTree_pair_gamma β hβ μ U huo hN h.zt (hmem z (by simp)) (hmem t (by simp)) hcx).trans
          (congrArg (fun r : ClockLevel => Gamma β μ r) hcl)
      apply congrArg (clockGateProduct (hardClockGate q) gs U * ·)
      change m (fun z => (kA z || kB z) || kC z) U -
        m kA U*m (fun z => kB z || kC z) U -
        m kB U*m (fun z => kA z || kC z) U -
        m (fun z => kA z || kB z) U*m kC U + 2*(m kA U*m kB U*m kC U) = f U
      rw [hA,hB,hC]
      unfold f
      ring

end
end SKSharp.Scalar
