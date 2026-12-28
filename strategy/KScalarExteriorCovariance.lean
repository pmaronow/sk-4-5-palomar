module
public import KScalarOutsidePairReadout
public import KScalarSpineFubini
public import KChoiceFrameMeas

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup Multiset
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat

variable {X : Type}

def exteriorCovariance (β : ℝ) (μ : Paper.ParisiMeasure)
    (S : Spine X) (o p x y : X) (q : ClockLevel) : ℝ :=
  let B := keepPair x y
  let K (z : X) := keepPair o p z || B z
  scalarSpineLift β μ K 0 S (conditionalMoment β μ gradientSquare (S.cut 0) q) 0-
    Gamma β μ q*scalarSpineLift β μ B 0 S (fun _ => 1) 0

def oneInsideCovariance (β : ℝ) (μ : Paper.ParisiMeasure)
    (S : Spine X) (o p x y : X) (q : ClockLevel) : ℝ :=
  let B := keepPair x y
  let K (z : X) := keepPair o p z || B z
  scalarSpineLift β μ K 0 S (signedContinuationSquare β μ (S.cut 0) q) 0-
    Gamma β μ q*scalarSpineLift β μ B 0 S (signedContinuationMass β μ (S.cut 0)) 0

set_option maxHeartbeats 1400000 in
theorem scalarCovariance_exterior_pair (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (S : Spine X) (o p x y : X) (q : ClockLevel) (hop : o≠p) (hQ : S.cut 0≤q)
    (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p)
    (hV : S.ContinuationValid 0 (scalarPairTree o p q))
    (hN : (S.plug (scalarPairTree o p q)).labels.Nodup) :
    scalarCovariance β μ (keepPair o p) (keepPair x y) (S.plug (scalarPairTree o p q)) =
      exteriorCovariance β μ S o p x y q := by
  let T := scalarPairTree o p q
  let R := S.plug T
  let A := keepPair o p
  let B := keepPair x y
  let K (z : X) := A z || B z
  have hSo := (S.ordered_plug_split 0 T (R.weak_order_of_before 0 hV.ordered hV.before)).1
  have hO : o∈T.labels := by simp [T,scalarPairTree_labels]
  have hP : p∈T.labels := by simp [T,scalarPairTree_labels]
  have hS := S.omitsOutside_of_plug_nodup T hN hP
  have hG := scalarPairTree_pair_geometry q o p hop
  have hSep : ¬R.shareLeaf o p := fun h => hG.1 ((S.shareLeaf_plug T o p hS).mp h)
  have hLv : R.sharedLevel o p=q := (S.sharedLevel_plug T o p hO hP hS).trans hG.2
  have hA := maskedScalarTree_pair_gamma β hβ μ R hV.ordered hN hop (S.mem_plug T hO) (S.mem_plug T hP) hSep
  rw [hLv] at hA
  have hB (z : X) (hz : z∈T.labels) : B z=false := by
    rw [scalarPairTree_labels] at hz
    simp only [mem_cons,notMem_zero,or_false] at hz
    rcases hz with hz|hz <;> subst z
    · exact keepPair_false_of_ne x y o (Ne.symm hxo) (Ne.symm hyo)
    · exact keepPair_false_of_ne x y p (Ne.symm hxp) (Ne.symm hyp)
  have hK₁ : K o=true := by simp only [K,A,keepPair_first_true,Bool.true_or]
  have hK₂ : K p=true := by simp only [K,A,keepPair_second_true,Bool.true_or]
  change maskedScalarTree β μ 0 K R 0-maskedScalarTree β μ 0 A R 0*maskedScalarTree β μ 0 B R 0=_
  rw [hA,scalarSpineLift_plug β μ K 0 S hSo,scalarSpineLift_plug β μ B 0 S hSo,
    funext (maskedScalarTree_binary_square β μ (S.cut 0) q hQ o p K hK₁ hK₂),
    funext (maskedScalarTree_eq_one_of_unselected β μ (S.cut 0) B T hB)]
  rfl

set_option maxHeartbeats 2400000 in
theorem scalarCovariance_choose_one_inside (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (hμ : μ∈scalarFloor s)
    (S : Spine X) (o p x y : X) (q : ClockLevel) (hop : o≠p) (hQ : S.cut 0<q)
    (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p)
    (hx : x∉(S.plug (scalarPairTree o p q)).labels)
    (hV : S.ContinuationValid 0 (scalarPairTree o p q))
    (hN : (S.plug (scalarPairTree o p q)).labels.Nodup) :
    (scalarPairTree o p q).choose (nativeScalarWeights μ s) x (S.cut 0)
      (fun U => scalarCovariance β μ (keepPair o p) (keepPair x y) (S.plug U)) =
      oneInsideCovariance β μ S o p x y q := by
  let T := scalarPairTree o p q
  let R := S.plug T
  let t := S.cut 0
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let A := keepPair o p
  let B := keepPair x y
  let K (z : X) := A z || B z
  let M (b : X→Bool) := scalarSelected β μ b
  let G (b : X→Bool) (U : CompactTree X) := M b (S.plug U)
  let L (f : CompactTree X→ℝ) := T.run w t [x] f
  let W := nativeScalarWeights_bounded μ s hs
  have hWL := nativeScalarWeights_left_measurable μ s
  have hWR := nativeScalarWeights_right_measurable μ s
  have hTo := S.strict_plug_split T hV.ordered
  have hSo := (S.ordered_plug_split 0 T (R.weak_order_of_before 0 hV.ordered hV.before)).1
  have hO : o∈T.labels := by simp [T,scalarPairTree_labels]
  have hP : p∈T.labels := by simp [T,scalarPairTree_labels]
  have hG := scalarPairTree_pair_geometry q o p hop
  have hCh (b : X→Bool) : L (G b)=
      scalarSpineLift β μ b 0 S (fun v => T.choose w x t (fun U => maskedScalarTree β μ t b U v)) 0 := by
    have hDiff := maskedScalarTree_borel β μ t b
    have hBound (v : ℝ) (U : CompactTree X) : ‖maskedScalarTree β μ t b U v‖≤1 :=
      (scalarTreeValue_control β μ (selectTreeMarks b U) t).2 v
    have he := (scalarSpineLift_run β hβ μ b 0 S w W zero_le_one hWL hWR t [x] T
      (fun v U => maskedScalarTree β μ t b U v) hDiff hBound 0).symm
    have hh (U : CompactTree X) : scalarSpineLift β μ b 0 S (maskedScalarTree β μ t b U) 0=G b U :=
      (scalarSpineLift_plug β μ b 0 S hSo U 0).symm
    simp_rw [hh] at he
    exact he
  have hMeas (b : X→Bool) : TreeTestMeasurable (fun _ : Unit => G b) := by
    intro shape
    exact (S.plug_clockMeasurable (f := fun r : Unit × CompactShape.clocks shape => CompactShape.realize shape r.2)
      ⟨shape,Prod.snd,measurable_snd,fun _ => rfl⟩).test (scalarSelected_measurable β μ b)
  have hGb (b : X→Bool) (U : CompactTree X) : ‖G b U‖≤1 := scalarSelected_bound β μ b (S.plug U)
  have hProdMeas : TreeTestMeasurable (fun _ : Unit => fun U => G A U*G B U) :=
    fun J => (hMeas A J).mul (hMeas B J)
  have hProdB (U : CompactTree X) : ‖G A U*G B U‖≤1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hGb B U)).trans (hGb A U)
  have hProd : L (fun U => G A U*G B U)=Gamma β μ q*L (G B) := by
    unfold L
    rw [←CompactTree.run_mulConst]
    let F (U : CompactTree X) := if U.trimKeep (fun z => z=o∨z=p)=T.trimKeep (fun z => z=o∨z=p) then
      G A U*G B U else Gamma β μ q*G B U
    calc
      _ = T.run w t [x] F := T.run_congr_ignoredTrim w t [x] hTo (fun z => z=o∨z=p)
        (fun z hz hz' => (List.mem_singleton.mp hz ▸ hz').elim hxo hxp) _ _
        (fun U _ h => (ite_eq_left h).symm)
      _ = _ := ?_
    apply T.run_congr_chronology_labels w t [x] hTo hV.beforeCut
    intro U hU hUb hUL
    unfold F
    split_ifs with hu
    swap
    · rfl
    have hL : U.labels=x ::ₘ T.labels := by
      simpa only [coe_singleton,Multiset.singleton_add] using hUL
    have hLu : (S.plug U).labels=x ::ₘ R.labels := by
      rw [Spine.plug_labels,hL,Spine.plug_labels,add_cons]
    have hN' : (S.plug U).labels.Nodup := hLu.symm ▸ nodup_cons.mpr ⟨hx,hN⟩
    have hUn : U.labels.Nodup := (nodup_add.mp ((S.plug_labels U) ▸ hN')).2.1
    have ho : o∈U.labels := hL.symm ▸ mem_cons_of_mem hO
    have hp : p∈U.labels := hL.symm ▸ mem_cons_of_mem hP
    have hO' : (S.plug U).orderedForks := by
      exact S.strict_plug_replace T U 0 hV.ordered hU hUb
    have hGeom := U.trim_pair_geometry (fun z => z=o∨z=p) T hU (Or.inl rfl) (Or.inr rfl)
      (count_eq_one_of_mem hUn ho) (count_eq_one_of_mem hUn hp) (hu.trans (scalarPairTree_trimKeep_original q o p))
    have hOut := S.omitsOutside_of_plug_nodup U hN' hp
    have hh : ¬(S.plug U).shareLeaf o p := fun h =>
      hG.1 (hGeom.1.mp ((S.shareLeaf_plug U o p hOut).mp h))
    have he : (S.plug U).sharedLevel o p=q :=
      (S.sharedLevel_plug U o p ho hp hOut).trans (hGeom.2.trans hG.2)
    have hA := maskedScalarTree_pair_gamma β hβ μ (S.plug U) hO' hN' hop (S.mem_plug U ho) (S.mem_plug U hp) hh
    rw [he] at hA
    rw [show G A U=Gamma β μ q from hA]
  have hK₁ : K o=true := by simp only [K,A,keepPair_first_true,Bool.true_or]
  have hK₂ : K p=true := by simp only [K,A,keepPair_second_true,Bool.true_or]
  have hKx : K x=true := by simp only [K,B,keepPair_first_true,Bool.or_true]
  have hBx : B x=true := keepPair_first_true x y
  have hBo : B o=false := keepPair_false_of_ne x y o (Ne.symm hxo) (Ne.symm hyo)
  have hBp : B p=false := keepPair_false_of_ne x y p (Ne.symm hxp) (Ne.symm hyp)
  change L (fun U => G K U-G A U*G B U)=_
  unfold L at ⊢
  rw [T.run_static_sub w W zero_le_one hWL hWR t [x] _ _ (hMeas K) hProdMeas (hGb K) hProdB]
  change L (G K)-L (fun U => G A U*G B U)=_
  rw [hProd,hCh K,hCh B,
    funext (scalarPairTree_choose_joint_mask β hβ μ s hs hμ t q hQ o p x K hK₁ hK₂ hKx),
    funext (scalarPairTree_choose_mass_mask β hβ μ s hs hμ t q hQ o p x B hBo hBp hBx)]
  rfl

end
end SKSharp.Scalar
