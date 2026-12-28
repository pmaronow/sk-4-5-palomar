module
public import HeatFarEnvelope
public import HeatChoiceEnvelope

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

variable (D : Trial)

set_option maxHeartbeats 1300000

abbrev fourthReplica (q : Level) : ℝ := ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q

theorem freeReal_mass {ν : Measure Level} (hν : ν≤freeMeasure D) : ν.real univ≤1 := by
  have h₀ : (freeMeasure D).real univ≤1 := by
    unfold freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith only [D.floorRange.1]
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  exact (ENNReal.toReal_mono (measure_ne_top (freeMeasure D) _) (hν univ)).trans h₀

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
  {ν θ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure θ]

theorem farEnvelope_integral_aux {t p : Y → Level} {b : Budget} (d : b.Valid D χ t) {u : ℝ}
    (hu : 0<u) (hh : 0≤b.h) (ht : Measurable t) (hp : Measurable p)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) (hν : ν≤freeMeasure D) (s : Level → Level) (hs : Measurable s) :
    (∫ z, ∫ q, farEnvelope D d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q (s q) ∂ν ∂χ) ≤
      5*(primary b u*(∫ q, fourthReplica D q ∂freeMeasure D)+16*secondary b u) := by
  let F (z : Y) (q : Level) := farEnvelope D d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q (s q)
  let C := 5*((2/|b.w|)^(b.j+1)*(2:ℝ)^4)
  have hM : Measurable (Function.uncurry F) := farEnvelope_measurable D d.localEstimates.ht b.w (b.j+1) 4
    (t ∘ Prod.fst) (p ∘ Prod.fst) Prod.snd (s ∘ Prod.snd)
    (ht.comp measurable_fst) (hp.comp measurable_fst) measurable_snd (hs.comp measurable_snd)
  have h₀ (z q) : 0≤F z q := farEnvelope_nonneg D d.localEstimates.hN d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q (s q)
  have hI : Integrable (Function.uncurry F) (χ.prod ν) :=
    Integrable.of_bound hM.aestronglyMeasurable C (.of_forall fun x => by
      rw [Function.uncurry_apply_pair,Real.norm_of_nonneg (h₀ x.1 x.2)]
      exact farEnvelope_bound D d.localEstimates.hN d.localEstimates.ht b.w (b.j+1) 4 (t x.1) (p x.1) x.2 (s x.2))
  have hJC := centered_replicaMoment_integrable D d.localEstimates.ht 4
  have hJ : Integrable (fourthReplica D) ν := hJC.mono_measure hν
  have hp₀ : 0 ≤ primary b u := (cost_cut d hu 0 (.of_forall fun _ => Or.inl (ae_eq_refl _))).main
  have he₀ : 0 ≤ secondary b u := (cost_cut d hu 0 (.of_forall fun _ => Or.inl (ae_eq_refl _))).error
  have hPay (q : Level) : (∫ z, F z q ∂χ)≤5*(primary b u*fourthReplica D q+16*secondary b u) := by
    have h := (farEnvelope_majorant D d hu hh q (s q) 4 p hCut).bound (.of_forall fun z => h₀ z q)
    have hi (z : ForkSample D) : |centeredOverlap D q z|^4=centeredOverlap D q z^4 := by
      rw [← abs_pow,abs_of_nonneg (by positivity)]
    simpa only [fourthReplica,hi,show (2:ℝ)^4=16 by norm_num,mul_comm (secondary b u)] using h
  have hData : Integrable (fun q => primary b u*fourthReplica D q+16*secondary b u) ν :=
    (hJ.const_mul _).add (integrable_const _)
  have hJu : 0≤ᵐ[freeMeasure D] fourthReplica D := .of_forall fun _ => integral_nonneg fun _ => by positivity
  change (∫ z, ∫ q, F z q ∂ν ∂χ)≤_
  rw [integral_integral_swap hI]
  refine (integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun z => h₀ z q)
    (hData.const_mul 5) (.of_forall hPay)).trans ?_
  rw [integral_const_mul,integral_add (hJ.const_mul _) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (integral_mono_measure hν hJu hJC) hp₀)
    (mul_le_mul_of_nonneg_right (freeReal_mass D hν) (mul_nonneg (by norm_num) he₀) |>.trans_eq (one_mul _))) (by norm_num)

theorem farEnvelope_integral {t p : Y → Level} {b : Budget} (d : b.Valid D χ t) {u : ℝ}
    (hu : 0<u) (hh : 0≤b.h) (ht : Measurable t) (hp : Measurable p)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) (hν : ν≤freeMeasure D) (s : Level) :
    (∫ z, ∫ q, farEnvelope D d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q s ∂ν ∂χ) ≤
      5*(primary b u*(∫ q, fourthReplica D q ∂freeMeasure D)+16*secondary b u) :=
  farEnvelope_integral_aux D d hu hh ht hp hCut hν (fun _ => s) measurable_const

theorem farEnvelope_double_integral {t p : Y → Level} {b : Budget} (d : b.Valid D χ t) {u : ℝ}
    (hu : 0<u) (hh : 0≤b.h) (ht : Measurable t) (hp : Measurable p)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) (hν : ν≤freeMeasure D) (hθ : θ≤freeMeasure D) :
    (∫ z, ∫ q, ∫ s, farEnvelope D d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q s ∂θ ∂ν ∂χ) ≤
      5*(primary b u*(∫ q, fourthReplica D q ∂freeMeasure D)+16*secondary b u) := by
  let F (z : Y) (q s : Level) := farEnvelope D d.localEstimates.ht b.w (b.j+1) 4 (t z) (p z) q s
  let C := 5*((2/|b.w|)^(b.j+1)*(2:ℝ)^4)
  let K := 5*(primary b u*(∫ q, fourthReplica D q ∂freeMeasure D)+16*secondary b u)
  have hn (z q s) : 0≤F z q s := farEnvelope_nonneg D d.localEstimates.hN d.localEstimates.ht b.w (b.j+1) 4
    (t z) (p z) q s
  have hb (z q s) : F z q s≤C := farEnvelope_bound D d.localEstimates.hN d.localEstimates.ht b.w (b.j+1) 4
    (t z) (p z) q s
  have hM : Measurable (fun ω : Y×Level×Level => F ω.1 ω.2.1 ω.2.2) :=
    farEnvelope_measurable D d.localEstimates.ht b.w (b.j+1) 4 (t ∘ Prod.fst) (p ∘ Prod.fst)
      (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) (ht.comp measurable_fst) (hp.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hI (z : Y) : Integrable (Function.uncurry (F z)) (ν.prod θ) :=
    Integrable.of_bound (hM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (.of_forall fun ω => by rw [Function.uncurry_apply_pair,Real.norm_of_nonneg (hn z ω.1 ω.2)]; exact hb z ω.1 ω.2)
  let G (z : Y) (s : Level) := ∫ q, F z q s ∂ν
  have hg : Measurable (Function.uncurry G) := by
    let readY (z : (Y×Level)×Level) : Y := z.1.1
    let readQ (z : (Y×Level)×Level) : Level := z.2
    let readS (z : (Y×Level)×Level) : Level := z.1.2
    have hY : Measurable readY := measurable_fst.fst
    have hQ : Measurable readQ := measurable_snd
    have hS : Measurable readS := measurable_fst.snd
    have h := farEnvelope_measurable D d.localEstimates.ht b.w (b.j+1) 4 (t ∘ readY) (p ∘ readY)
      readQ readS (ht.comp hY) (hp.comp hY) hQ hS
    exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hG₀ (z s) : 0≤G z s := integral_nonneg fun q => hn z q s
  have hG₁ (z s) : G z s≤C :=
    ((integral_mono_of_nonneg (.of_forall fun q => hn z q s) (integrable_const C) (.of_forall fun q => hb z q s)).trans_eq
      (by rw [integral_const,smul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (freeReal_mass D hν) (by unfold C; positivity)).trans_eq (one_mul _))
  have hGi : Integrable (Function.uncurry G) (χ.prod θ) := Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall fun ω => by rw [Function.uncurry_apply_pair,Real.norm_of_nonneg (hG₀ ω.1 ω.2)]; exact hG₁ ω.1 ω.2)
  have hp₀ : 0 ≤ primary b u := (cost_cut d hu 0 (.of_forall fun _ => Or.inl (ae_eq_refl _))).main
  have he₀ : 0 ≤ secondary b u := (cost_cut d hu 0 (.of_forall fun _ => Or.inl (ae_eq_refl _))).error
  have hK : 0≤K := by unfold K; positivity
  change (∫ z, ∫ q, ∫ s, F z q s ∂θ ∂ν ∂χ)≤K
  calc
    _ = ∫ z, ∫ s, G z s ∂θ ∂χ := integral_congr_ae (.of_forall fun z => integral_integral_swap (hI z))
    _ = ∫ s, ∫ z, G z s ∂χ ∂θ := integral_integral_swap hGi
    _ ≤ ∫ _s : Level, K∂θ := integral_mono_of_nonneg (.of_forall fun s => integral_nonneg fun z => hG₀ z s)
      (integrable_const K) (.of_forall fun s => farEnvelope_integral D d hu hh ht hp hCut hν s)
    _ = θ.real univ*K := by rw [integral_const,smul_eq_mul]
    _ ≤ K := (mul_le_mul_of_nonneg_right (freeReal_mass D hθ) hK).trans_eq (one_mul _)

end
end SKSharp.Heat.Spine
