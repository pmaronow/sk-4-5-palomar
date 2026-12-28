module
public import KEarlierGeometry
public import KCompactIntegrate

@[expose] public section

open MeasureTheory Set Filter Multiset SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

abbrev CompactPayoffMeasurable (f : CompactTree X → ℝ) :=
  TreeTestMeasurable (fun _ : Unit => f)

theorem branchFamily_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f)
    (x : X) : TreeTestMeasurable (fun q : ClockLevel => fun T => f (CompactTree.branchAt q x T)) := by
  intro T
  have hm : Measurable (fun p : ClockLevel×clocks T => (((),p.1),p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (hf.birth x T).comp hm

private theorem shape_twoBirth_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f)
    (q : ClockLevel) (o p x y : X) :
    Measurable (fun v : ClockLevel×ClockLevel =>
      f (CompactTree.branchAt v.1 y (CompactTree.branchAt v.2 x (scalarPairTree o p q)))) := by
  have h := ((hf.birth y).birth x).eval (scalarPairTree o p q)
  have harg : Measurable (fun v : ClockLevel×ClockLevel => (((),v.1),v.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact h.comp harg

private def leafShape (x : X) : CompactShape X := .leaf (x ::ₘ 0)
private def pairShape (x y : X) : CompactShape X := .fork (.cons (leafShape x) (.cons (leafShape y) .nil))

private theorem shape_commonBirth_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f)
    (q : ClockLevel) (o p x y : X) :
    Measurable (fun v : ClockLevel×ClockLevel => f (scalarPairCommonBirth v.1 v.2 q o p x y)) := by
  let S : CompactShape X := .fork (.cons (pairShape o p) (.cons (pairShape x y) .nil))
  let a (v : ClockLevel×ClockLevel) : Unit×clocks S :=
    ((),(v.1,((q,((),((),()))),((v.2,((),((),()))),()))))
  have ha : Measurable a :=
    measurable_const.prodMk (measurable_fst.prodMk
      (measurable_const.prodMk ((measurable_snd.prodMk measurable_const).prodMk measurable_const)))
  exact (hf S).comp ha

private theorem shape_twoBorn_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f)
    (q : ClockLevel) (o p x y : X) :
    Measurable (fun z : ClockLevel => f (scalarPairTwoBorn z q o p x y)) := by
  let S : CompactShape X := .fork (.cons (leafShape y) (.cons (pairShape o p) (.cons (leafShape x) .nil)))
  let a (z : ClockLevel) : Unit×clocks S := ((),(z,((),((q,((),((),()))),((),())))))
  have ha : Measurable a := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (hf S).comp ha

theorem earlyTriangle_swap (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l q : ClockLevel)
    (F : ClockLevel → ClockLevel → ℝ) (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ r z, ‖F r z‖ ≤ B) :
    IntegrableOn (fun z => ∫ r in Ioo l z, F r z ∂ν) (Ioo l q) ν ∧
    IntegrableOn (fun r => ∫ z in Ioo r q, F r z ∂ν) (Ioo l q) ν ∧
    (∫ z in Ioo l q, ∫ r in Ioo l z, F r z ∂ν ∂ν) =
      ∫ r in Ioo l q, ∫ z in Ioo r q, F r z ∂ν ∂ν := by
  let θ := ν.restrict (Ioo l q)
  let H := {v : ClockLevel×ClockLevel | v.1 < v.2}.indicator (Function.uncurry F)
  have hH : Measurable H := hF.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hHi : Integrable H (θ.prod θ) :=
    (integrable_const B).mono' hH.aestronglyMeasurable (.of_forall fun v => by
      unfold H
      by_cases hv : v.1 < v.2
      · simpa only [indicator_of_mem (show v ∈ {p : ClockLevel×ClockLevel | p.1 < p.2} from hv),
          Function.uncurry_def] using hb v.1 v.2
      · simpa only [indicator_of_notMem (show v ∉ {p : ClockLevel×ClockLevel | p.1 < p.2} from hv),norm_zero] using hB)
  have h₁ (z : ClockLevel) (hz : z ∈ Ioo l q) :
      (∫ r in Ioo l z, F r z ∂ν) = ∫ r, H (r,z) ∂θ := by
    have he (r : ClockLevel) : H (r,z) = (Iio z).indicator (fun r => F r z) r := rfl
    simp_rw [he,integral_indicator measurableSet_Iio]
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hs : Iio z ∩ Ioo l q = Ioo l z := Set.ext fun _ =>
      ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hz.2⟩⟩
    rw [hs]
  have h₂ (r : ClockLevel) (hr : r ∈ Ioo l q) :
      (∫ z in Ioo r q, F r z ∂ν) = ∫ z, H (r,z) ∂θ := by
    have he (z : ClockLevel) : H (r,z) = (Ioi r).indicator (fun z => F r z) z := rfl
    simp_rw [he,integral_indicator measurableSet_Ioi]
    rw [Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi r ∩ Ioo l q = Ioo r q := Set.ext fun _ =>
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.1.trans h.1,h.2⟩⟩
    rw [hs]
  have h₁' : (fun z => ∫ r in Ioo l z, F r z ∂ν) =ᵐ[θ] (fun z => ∫ r, H (r,z) ∂θ) :=
    (ae_restrict_mem measurableSet_Ioo).mono h₁
  have h₂' : (fun r => ∫ z in Ioo r q, F r z ∂ν) =ᵐ[θ] (fun r => ∫ z, H (r,z) ∂θ) :=
    (ae_restrict_mem measurableSet_Ioo).mono h₂
  refine ⟨hHi.integral_prod_right.congr h₁'.symm,hHi.integral_prod_left.congr h₂'.symm,?_⟩
  rw [integral_congr_ae h₁',integral_congr_ae h₂']
  exact (integral_integral_swap (f := fun r z => H (r,z)) hHi).symm

def earlierBinaryDensity (w : CompactWeights) (lower z q : ClockLevel)
    (o p x y : X) (f : CompactTree X → ℝ) : ℝ :=
  (-CompactTree.choose w x z (scalarPairTree o p q) (fun T => f (CompactTree.branchAt z y T))-
    CompactTree.choose w y z (scalarPairTree o p q) (fun T => f (CompactTree.branchAt z x T))-
    (w.left z-2*w.right z)*f (scalarPairTwoBorn z q o p x y)+
    ∫ r in Ioo lower z, f (scalarPairCommonBirth r z q o p x y) ∂w.free)

private theorem binaryLateChoice_integral {E : Type} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m)
    (hC₀ : 0 ≤ C) (hL : Measurable w.left) (hR : Measurable w.right)
    (q : ClockLevel) (o p x : X) (F : E → CompactTree X → ℝ) (hF : TreeTestMeasurable F)
    (hC : ∀ e T, ‖F e T‖ ≤ C) :
    binaryLateChoice w q o p x (fun T => ∫ e, F e T ∂ν) =
      ∫ e, binaryLateChoice w q o p x (F e) ∂ν := by
  have he (g : CompactTree X → ℝ) :
      CompactTree.choose w x q (scalarPairTree o p q) g = binaryLateChoice w q o p x g := by
    rw [choose_binary_split w q q o p x g,Set.Ioo_self,setIntegral_empty,sub_zero]
  simp_rw [←he]
  exact CompactTree.choose_integral ν w hw hC₀ hL hR x q _ F hF hC

set_option maxHeartbeats 900000 in

theorem run_earlier_binary_reassembled (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C B : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (lower q : ClockLevel) (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p)
    (W : ClockLevel → ℝ) (hW : Measurable W) (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (f : CompactTree X → ℝ) (hf : CompactPayoffMeasurable f) (hC : 0 ≤ C) (hfb : ∀ T, ‖f T‖ ≤ C) :
    (CompactTree.run w lower [x,y] (scalarPairTree o p q) (earlierSplitTest q x y W f) =
      ∫ z in Ioo lower q, W z*earlierBinaryDensity w lower z q o p x y f ∂w.free) ∧
    IntegrableOn (fun z => W z*earlierBinaryDensity w lower z q o p x y f) (Ioo lower q) w.free := by
  let η := w.free
  let θ := η.restrict (Ioo lower q)
  let T := scalarPairTree o p q
  let A (r : ClockLevel) := W r*CompactTree.choose w y r T (fun U => f (CompactTree.branchAt r x U))
  let D (r : ClockLevel) := (w.left r-2*w.right r)*(W r*f (scalarPairTwoBorn r q o p x y))
  let G (r z : ClockLevel) := W z*f (scalarPairCommonBirth r z q o p x y)
  let J (z r : ClockLevel) := W z*f (CompactTree.branchAt z y (CompactTree.branchAt r x T))
  let K (r : ClockLevel) := binaryLateChoice w q o p x (fun U => -W r*f (CompactTree.branchAt r y U))
  have hG : Measurable (Function.uncurry G) := hW.comp measurable_snd |>.mul (shape_commonBirth_measurable hf q o p x y)
  have hJ : Measurable (Function.uncurry J) := hW.comp measurable_fst |>.mul (shape_twoBirth_measurable hf q o p x y)
  have hGb (r z : ClockLevel) : ‖G r z‖ ≤ B*C := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul (hWb z) (hfb _) (norm_nonneg _) hB
  have hJb (z r : ClockLevel) : ‖J z r‖ ≤ B*C := by
    unfold J
    rw [norm_mul]
    exact mul_le_mul (hWb z) (hfb _) (norm_nonneg _) hB
  obtain ⟨hG₁,hG₂,hGswap⟩ := earlyTriangle_swap η lower q G hG (mul_nonneg hB hC) hGb
  obtain ⟨hJ₁,hJ₂,hJswap⟩ := earlyTriangle_swap η lower q J hJ (mul_nonneg hB hC) hJb
  have hAm : Measurable A := hW.mul ((branchFamily_measurable hf x).choose_moving w hL hR y measurable_id T)
  have hAi : Integrable A θ := by
    refine (integrable_const (B*((1+b+m)*(T.size:ℝ)^2*C))).mono' hAm.aestronglyMeasurable
      (.of_forall fun r => ?_)
    unfold A
    rw [norm_mul]
    exact mul_le_mul (hWb r) (T.choose_bound w hw hC y r _ (fun U _ => hfb (CompactTree.branchAt r x U)))
      (norm_nonneg _) hB
  have hDm : Measurable D := (hL.sub (measurable_const.mul hR)).mul (hW.mul (shape_twoBorn_measurable hf q o p x y))
  have hDi : Integrable D θ := by
    refine (integrable_const ((3*b)*(B*C))).mono' hDm.aestronglyMeasurable (.of_forall fun r => ?_)
    unfold D
    rw [norm_mul,norm_mul]
    refine mul_le_mul ?_ (mul_le_mul (hWb r) (hfb _) (norm_nonneg _) hB) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,show ‖(2:ℝ)‖ = 2 from by norm_num]
      exact (add_le_add (hw.left r) (mul_le_mul_of_nonneg_left (hw.right r) (by norm_num))).trans_eq (by ring)
    · exact mul_nonneg (by norm_num) hw.b_nonneg
  have hKm : TreeTestMeasurable (fun r : ClockLevel => fun U => -W r*f (CompactTree.branchAt r y U)) := by
    intro S
    exact ((hW.comp measurable_fst).neg).mul (branchFamily_measurable hf y S)
  have hKb (r : ClockLevel) (U : CompactTree X) : ‖-W r*f (CompactTree.branchAt r y U)‖ ≤ B*C := by
    rw [norm_mul,norm_neg]
    exact mul_le_mul (hWb r) (hfb _) (norm_nonneg _) hB
  have hKeq (r : ClockLevel) : K r = CompactTree.choose w x q T (fun U => -W r*f (CompactTree.branchAt r y U)) := by
    rw [choose_binary_split w q q,Set.Ioo_self,setIntegral_empty,sub_zero]
  have hKi : Integrable K θ := by
    rw [funext hKeq]
    exact hKm.choose_integrable θ w hw (mul_nonneg hB hC) hKb hL hR x q T
  have hKint : binaryLateChoice w q o p x (fun U => -∫ r in Ioo lower q, W r*f (CompactTree.branchAt r y U) ∂η) =
      ∫ r, K r ∂θ := by
    simp_rw [←integral_neg,←neg_mul]
    exact binaryLateChoice_integral θ w hw (mul_nonneg hB hC) hL hR q o p x _ hKm hKb
  have hRaw := run_earlier_binary_raw w lower q o p x y hxy hxo hxp hyo hyp W f
  rw [hKint] at hRaw
  have outer_split : (∫ r, A r-(∫ z in Ioo r q, G r z ∂η)+D r-(∫ z in Ioo lower r, J z r ∂η) ∂θ) =
      (∫ r, A r ∂θ)-(∫ r, ∫ z in Ioo r q, G r z ∂η ∂θ)+(∫ r, D r ∂θ)-
        (∫ r, ∫ z in Ioo lower r, J z r ∂η ∂θ) := by
    have h₁ : Integrable (fun r => A r-(∫ z in Ioo r q, G r z ∂η)) θ := hAi.sub hG₂
    have h₂ : Integrable (fun r => A r-(∫ z in Ioo r q, G r z ∂η)+D r) θ := h₁.add hDi
    rw [integral_sub h₂ hJ₁,integral_add h₁ hDi,integral_sub hAi hG₂]
  rw [outer_split,←hGswap,hJswap] at hRaw
  have hpoint (z : ClockLevel) :
      W z*earlierBinaryDensity w lower z q o p x y f =
        K z-(A z-(∫ r in Ioo lower z, G r z ∂η)+D z-(∫ r in Ioo z q, J z r ∂η)) := by
    have hK' : K z = -W z*binaryLateChoice w q o p x (fun U => f (CompactTree.branchAt z y U)) := by
      rw [hKeq,CompactTree.choose_mulConst,choose_binary_split w q q,Set.Ioo_self,setIntegral_empty,sub_zero]
    have hFx : CompactTree.choose w x z T (fun U => f (CompactTree.branchAt z y U)) =
        binaryLateChoice w q o p x (fun U => f (CompactTree.branchAt z y U))-
          ∫ r in Ioo z q, f (CompactTree.branchAt z y (CompactTree.branchAt r x T)) ∂η :=
      choose_binary_split w z q o p x _
    unfold earlierBinaryDensity
    change W z*(-CompactTree.choose w x z T (fun U => f (CompactTree.branchAt z y U))-
      CompactTree.choose w y z T (fun U => f (CompactTree.branchAt z x U))-
      (w.left z-2*w.right z)*f (scalarPairTwoBorn z q o p x y)+
      (∫ r in Ioo lower z, f (scalarPairCommonBirth r z q o p x y) ∂η)) = _
    rw [hFx,hK']
    simp only [A,D,G,J,integral_const_mul]
    ring
  have h₁ : Integrable (fun z => A z-(∫ r in Ioo lower z, G r z ∂η)) θ := hAi.sub hG₁
  have h₂ : Integrable (fun z => A z-(∫ r in Ioo lower z, G r z ∂η)+D z) θ := h₁.add hDi
  have h₃ : Integrable (fun z => A z-(∫ r in Ioo lower z, G r z ∂η)+D z-(∫ r in Ioo z q, J z r ∂η)) θ :=
    h₂.sub hJ₂
  constructor
  · rw [hRaw]
    change _ = ∫ z, W z*earlierBinaryDensity w lower z q o p x y f ∂θ
    simp_rw [hpoint]
    rw [integral_sub hKi h₃,integral_sub h₂ hJ₂,integral_add h₁ hDi,integral_sub hAi hG₁]
  · change Integrable (fun z => W z*earlierBinaryDensity w lower z q o p x y f) θ
    simp_rw [hpoint]
    exact hKi.sub h₃

end
end SKSharp.Scalar
