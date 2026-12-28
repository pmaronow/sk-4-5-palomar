module
public import ShortMixedScalarTie
public import KScalarMovingTie
public import KSitesLinearLimit

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open CompactShape SKSharp.Heat.Sites

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

private theorem pairTree_ordered (o p : X) (q : ClockLevel) :
    (scalarPairTree o p q).orderedForks := by
  simp [scalarPairTree,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]

private theorem pairTree_before (o p : X) (q : ClockLevel) (hq : 0<q) :
    Sites.Before 0 (scalarPairTree o p q) := by
  intro r P h
  cases h
  exact hq

theorem retainedDoubleRun_omittedFirst (β : ℝ) (hβ : 0<β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s∈Ioc (0:ℝ) 1) (hμ : μ∈scalarFloor s) (hν : ∀ r, parisiFreeMeasure μ s {r}=0)
    (q : ClockLevel) (hq₀ : 0<q) (hq₁ : q<1) (hq : (μ : Measure Paper.Overlap) {q}=0)
    (o p x y z t : X) (hop : o≠p) (h : DoubleRetainedFresh o p x y z t)
    (K : X → Bool) (hK : K x=false ∨ K y=false) :
    retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t (scalarSelected β μ K)=0 := by
  let w := nativeScalarWeights μ s
  let T := scalarPairTree o p q
  let G : List (ClockGate X) := [(x,y,true),(z,t,true)]
  let G' : List (ClockGate X) := [(z,t,true),(x,y,true)]
  have hG (g : ClockGate X) (hg : g∈G) : g.1∈(↑([x,y,z,t]:List X) : Multiset X)+T.labels ∧
      g.2.1∈(↑([x,y,z,t]:List X) : Multiset X)+T.labels := by
    simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨Multiset.mem_add.mpr (Or.inl (by simp)),Multiset.mem_add.mpr (Or.inl (by simp))⟩
    · exact ⟨Multiset.mem_add.mpr (Or.inl (by simp)),Multiset.mem_add.mpr (Or.inl (by simp))⟩
  have hLists : [x,y,z,t].Perm [z,t,x,y] :=
    (List.perm_append_comm (l₁ := [x,y]) (l₂ := [z,t]))
  have e := scalarSelected_gatedRun_perm β hβ μ s hs hμ hν q hq₀ hq₁ T (pairTree_ordered o p q)
    (pairTree_before o p q hq₀) hLists (h.six_nodup hop q) K G hG
  have hh : (fun U => clockGateProduct (hardClockGate q) G U*scalarSelected β μ K U) =
      (fun U => clockGateProduct (hardClockGate q) G' U*scalarSelected β μ K U) := by
    funext U
    simp only [G,G',clockGateProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [mul_comm (clockGateFactor (hardClockGate q) (x,y,true) U)]
  rw [retainedDoubleRun_eq_gated w 0 q o p x y z t h]
  change T.run w 0 [x,y,z,t] _ = 0
  rw [e,hh,← retainedDoubleRun_eq_gated w 0 q o p z t x y h.swapped]
  exact scalarRetainedDouble_omittedSecond β hβ.ne' μ s ⟨hs.1.le,hs.2⟩ hμ 0 q hq₁ hq o p z t x y h.swapped K hK

theorem retainedDoubleRun_omittedObserved (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) (hμ : μ∈scalarFloor s) (hν : ∀ r, parisiFreeMeasure μ s {r}=0)
    (q : ClockLevel) (hq₀ : 0<q) (hq₁ : q<1) (o p x y z t : X) (hop : o≠p)
    (h : DoubleRetainedFresh o p x y z t) (K : X → Bool) (hK : K p=false) :
    retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t (scalarSelected β μ K)=0 := by
  let T := scalarPairTree o p q
  let ν := parisiFreeMeasure μ s
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite μ s
  let keep (a : X) : Prop := a≠p
  let G : List (ClockGate X) := [(x,y,true),(z,t,true)]
  have ho := pairTree_ordered o p q
  have hBefore := pairTree_before o p q hq₀
  have hTrim : T.trimKeep keep=some (.twig o) := by
    simp [T,keep,hop,scalarPairTree,CompactTree.twig,CompactTree.trimKeep,CompactForest.trimKeep]
  have hFree : s+ν.real univ=1 := by
    rw [measureReal_def,show ν univ=ENNReal.ofReal (1-s) from parisiFreeMeasure_univ μ s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
    ring
  have hMark (a : X) (ha : a∈[x,y,z,t]) : keep a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact h.xp
    · exact h.yp
    · exact (h.second p (by simp)).1
    · exact (h.second p (by simp)).2
  have hG (g : ClockGate X) (hg : g∈G) :
      (g.1∈(↑([x,y,z,t]:List X) : Multiset X)+T.labels ∧ g.2.1∈(↑([x,y,z,t]:List X) : Multiset X)+T.labels) ∧
      (keep g.1 ∧ keep g.2.1) := by
    simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨⟨Multiset.mem_add.mpr (Or.inl (by simp)),Multiset.mem_add.mpr (Or.inl (by simp))⟩,
        hMark x (by simp),hMark y (by simp)⟩
    · exact ⟨⟨Multiset.mem_add.mpr (Or.inl (by simp)),Multiset.mem_add.mpr (Or.inl (by simp))⟩,
        hMark z (by simp),hMark t (by simp)⟩
  rw [retainedDoubleRun_eq_gated _ 0 q o p x y z t h,T.run_nativeScalar_eq_ofFree μ s hs hμ 0 _ ho hBefore]
  exact run_gatedScalar_eraseFork β hβ μ ν s hFree hν q hq₁ T (.twig o) ho keep hTrim
    (by simp [CompactTree.twig,CompactTree.forkNodes]) o
    (by simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels])
    hop [x,y,z,t] hMark (h.six_nodup hop q) K (fun a ha he => by subst a; rw [hK] at ha; contradiction)
    G hG (x,y,true) (by simp [G]) rfl

mutual
  theorem selectTreeMarks_true : ∀ (T : CompactTree X), selectTreeMarks (fun _ => true) T=T
  | .leaf A => by simp [selectTreeMarks]
  | .fork q P => by
    change CompactTree.fork q (selectForestMarks (fun _ => true) P)=_
    rw [selectForestMarks_true]
  termination_by structural T => T

  theorem selectForestMarks_true : ∀ (P : CompactForest X), selectForestMarks (fun _ => true) P=P
  | .nil => rfl
  | .cons T P => by
    change CompactForest.cons (selectTreeMarks (fun _ => true) T) (selectForestMarks (fun _ => true) P)=_
    rw [selectTreeMarks_true,selectForestMarks_true]
  termination_by structural P => P
end

theorem retainedDoubleRun_allSelected (β : ℝ) (μ : Paper.ParisiMeasure) (w : CompactWeights) (q : ClockLevel)
    (o p x y z t : X) (h : DoubleRetainedFresh o p x y z t) :
    retainedDoubleRun w 0 q o p x y z t
      (scalarSelected β μ (fun c => (keepPair o p c || keepPair x y c) || keepPair z t c)) =
    retainedDoubleRun w 0 q o p x y z t (scalarRootValue β μ) := by
  let T := scalarPairTree o p q
  let K (c : X) := (keepPair o p c || keepPair x y c) || keepPair z t c
  simp only [retainedDoubleRun_eq_gated w 0 q o p x y z t h]
  refine run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T (pairTree_ordered o p q) _ _ ?_
  intro U hU _ hL
  apply congrArg (clockGateProduct (hardClockGate q) [(x,y,true),(z,t,true)] U * ·)
  have he : ∀ c∈U.labels, K c=true := by
    intro c hc
    rw [hL] at hc
    have hm : c∈[x,y,z,t,o,p] := by
      simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels] at hc ⊢
      tauto
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [K,keepPair]
    · simp [K,keepPair]
    · simp [K,keepPair]
    · simp [K,keepPair]
    · simp [K,keepPair]
    · simp [K,keepPair]
  change maskedScalarTree β μ 0 K U 0 = scalarRootValue β μ U
  rw [maskedScalarTree_congr_keep β μ 0 K (fun _ => true) U he]
  unfold maskedScalarTree scalarRootValue
  rw [selectTreeMarks_true]

theorem retainedDoubleRun_cumulant_curvature (β : ℝ) (hβ : 0<β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s∈Ioc (0:ℝ) 1) (hμ : μ∈scalarFloor s) (hν : ∀ r, parisiFreeMeasure μ s {r}=0)
    (q : ClockLevel) (hq₀ : 0<q) (hq₁ : q<1) (hq : (μ : Measure Paper.Overlap) {q}=0)
    (hCDF : ∀ u∈Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) u)
    (o p x y z t : X) (hop : o≠p) (h : DoubleRetainedFresh o p x y z t) :
    retainedDoubleRun (nativeScalarWeights μ s) 0 q o p x y z t
      (scalarThreeConnected β μ (keepPair o p) (keepPair x y) (keepPair z t)) =
      (4/(β^2)^2)*curvature (β^2) μ q := by
  let w := nativeScalarWeights μ s
  let R := retainedDoubleRun w 0 q o p x y z t
  let m := scalarSelected (X := X) β μ
  let A := keepPair o p
  let B := keepPair x y
  let C := keepPair z t
  let g := Gamma β μ q
  let a U := m (fun c => (A c || B c) || C c) U
  let b U := g*m (fun c => B c || C c) U
  let c U := g*m (fun c => A c || C c) U
  let d U := g*m (fun c => A c || B c) U
  let e (_ : CompactTree X) := 2*g^3
  have hs' : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hm (K : X → Bool) : Admissible (m K) := admissible_maskedScalarTree β μ 0 K 0
  have hg : Admissible (fun _ : CompactTree X => g) := Admissible.scalar_const g
  have ha : Admissible a := hm _
  have hb : Admissible b := hg.scalar_mul (hm _)
  have hc : Admissible c := hg.scalar_mul (hm _)
  have hd : Admissible d := hg.scalar_mul (hm _)
  have he : Admissible e := Admissible.scalar_const _
  have hb0 : R b=0 := by
    change retainedDoubleRun w 0 q o p x y z t (fun U => g*scalarSelected β μ (fun c => B c || C c) U)=0
    rw [retainedDoubleRun_scale w q o p x y z t h,
      retainedDoubleRun_omittedObserved β hβ.ne' μ s hs' hμ hν q hq₀ hq₁ o p x y z t hop h]
    · exact mul_zero _
    · simp [B,C,keepPair,h.xp.symm,h.yp.symm,(h.second p (by simp)).1.symm,(h.second p (by simp)).2.symm]
  have hc0 : R c=0 := by
    change retainedDoubleRun w 0 q o p x y z t (fun U => g*scalarSelected β μ (fun c => A c || C c) U)=0
    rw [retainedDoubleRun_scale w q o p x y z t h,
      retainedDoubleRun_omittedFirst β hβ μ s hs hμ hν q hq₀ hq₁ hq o p x y z t hop h]
    · exact mul_zero _
    · exact Or.inl (by simp [A,C,keepPair,h.xo,h.xp,(h.second x (by simp)).1.symm,(h.second x (by simp)).2.symm])
  have hd0 : R d=0 := by
    change retainedDoubleRun w 0 q o p x y z t (fun U => g*scalarSelected β μ (fun c => A c || B c) U)=0
    rw [retainedDoubleRun_scale w q o p x y z t h,
      scalarRetainedDouble_omittedSecond β hβ.ne' μ s hs' hμ 0 q hq₁ hq o p x y z t h]
    · exact mul_zero _
    · exact Or.inl (by simp [A,B,keepPair,(h.second o (by simp)).1,(h.second p (by simp)).1,
        (h.second x (by simp)).1,(h.second y (by simp)).1])
  have hOne : R (fun _ => 1)=0 := by
    have hZ := scalarRetainedDouble_omittedSecond β hβ.ne' μ s hs' hμ 0 q hq₁ hq o p x y z t h
      (fun _ => false) (Or.inl rfl)
    have hm' : scalarSelected β μ (fun _ : X => false)=fun _ => (1:ℝ) :=
      funext fun U => maskedScalarTree_empty β μ 0 U 0
    rw [hm'] at hZ
    exact hZ
  have hScale (v : ℝ) (F : CompactTree X → ℝ) : R (fun U => v*F U)=v*R F :=
    retainedDoubleRun_scale w q o p x y z t h v F
  have he0 : R e=0 := by
    have hEq : e=fun _ => (2*g^3)*(1:ℝ) := by funext U; simp [e]
    rw [hEq,hScale,hOne,mul_zero]
  have hne : Admissible (fun U => -e U) := by
    have hD := (Admissible.scalar_const (X := X) 0).scalar_sub he
    simpa only [zero_sub] using hD
  have hne0 : R (fun U => -e U)=0 := by
    have hEq : (fun U => -e U)=(fun U => (-1:ℝ)*e U) := by simp only [neg_one_mul]
    rw [hEq,hScale,he0,mul_zero]
  change R (scalarThreeConnected β μ A B C)=_
  have hTie := retainedDoubleRun_disconnected_coefficients β hβ.ne' μ s q o p x y z t hop h
  change R (scalarThreeConnected β μ A B C) = R (fun U => a U-b U-c U-d U+e U) at hTie
  rw [hTie]
  have hSum : (fun U => a U-b U-c U-d U+e U)=(fun U => a U-b U-c U-d U-(-e U)) := by
    funext U
    rw [sub_neg_eq_add]
  have hSub {F G : CompactTree X → ℝ} (hF : Admissible F) (hG : Admissible G) :
      R (fun U => F U-G U)=R F-R G :=
    retainedDoubleRun_sub μ s hs' q o p x y z t h hF hG
  rw [hSum,hSub (((ha.scalar_sub hb).scalar_sub hc).scalar_sub hd) hne,
    hSub ((ha.scalar_sub hb).scalar_sub hc) hd,hSub (ha.scalar_sub hb) hc,hSub ha hb,hb0,hc0,hd0,hne0]
  simp only [sub_zero]
  exact (retainedDoubleRun_allSelected β μ w q o p x y z t h).trans
    (scalarDoubleRun_retained_curvature β hβ μ s hs' hμ 0 q hq₁ hq hCDF o p x y z t h)

end
end SKSharp.Scalar
