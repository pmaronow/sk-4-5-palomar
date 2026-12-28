module
public import UActualComparison
public import UActualSiteMoment
public import UActualMoments
import all SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
  FiniteTerminalGenealogy SKUpper SKUpper.Marked
open scoped BigOperators Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKSharp
noncomputable section

open private sourceRestOverlap_site_change
  from SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5

def pairCubePrice (D : Trial) (q : Level) : ℝ :=
  momentPower D q .overlap 3 + (2/(D.N:ℝ))^3

theorem actualRawPairCube (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (heat : ActualSourceAxisDerivativeOn D) {k : ℕ} (hk : 0 < k) (H : HistoryTree k)
    (ζ : SourceParameters) (a b : Fin k) (hab : a ≠ b)
    (hq : pairMeet H.original (a,b) ∈ freeSupport D) :
    let q := pairMeet H.original (a,b)
    let C := D.β^2 * (4*(k:ℝ)^2+2*k+1)
    originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ a) (σ b)|^3) ≤
      (4*Real.exp (2*C))*pairCubePrice D q := by
  let q := pairMeet H.original (a,b)
  let C := D.β^2 * (4*(k:ℝ)^2+2*k+1)
  let ζ' := sourceAxis (fun _ => 0) 1 1
  let G := H.original
  let R := rawLaw (twoProbeRow D ζ') G.level G.tree
  let σ := fun y : Marked.RawSample ((D.N-1)+2) G.tree =>
    fun i => spinAt (G.labels i) y.2
  let p := fun y : Marked.RawSample ((D.N-1)+2) G.tree => sourcePhysicalSpin D 1 ∘ σ y
  let err := 2/(D.N:ℝ)
  let P : SourceTest D k := fun σ => |sourceDefect D q (σ a) (σ b)|^3
  have hR : IsProbabilityMeasure R :=
    (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ')).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ := hR
  have hP : ∀ σ, 0 ≤ P σ := fun _ => pow_nonneg (abs_nonneg _) _
  have hComparison := (actualSourcePositiveComparison D clock heat hk H P hP).2 ζ ζ'
  have hμ := (clock.2.2.2.2.2.2.2.2.2.2.1 _ hq).1
  obtain ⟨hOverlap,_,hPair⟩ := actualPhysicalSourceEndpoint D hN clock.1.1 clock k G 1
  have mp : Measurable p := Measurable.of_eval fun i =>
    (measurable_of_finite (sourcePhysicalSpin D (1:Fin 2))).comp
      ((measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  let Pay := fun v : Configuration D.N × Configuration D.N =>
    |overlap D.N v.1 v.2-expectedSelfOverlap D q|^3
  let pair := fun v : Fin k → Configuration D.N => (v a,v b)
  have hmap : R.map p = sourcePhysicalSpinsLaw D G 1 := rfl
  have hPay : integral R (fun y => Pay (pair (p y))) = momentPower D q .overlap 3 := by
    calc
      _ = ∫ v, Pay (pair v) ∂(R.map p) :=
        (integral_map (μ := R) mp.aemeasurable
          (measurable_of_finite (fun v : Fin k → Configuration D.N => Pay (pair v))).aestronglyMeasurable).symm
      _ = ∫ v, Pay v ∂((sourcePhysicalSpinsLaw D G 1).map pair) := by
        rw [hmap]
        exact (integral_map (measurable_of_finite pair).aemeasurable
          (measurable_of_finite Pay).aestronglyMeasurable).symm
      _ = _ := by
        rw [show (sourcePhysicalSpinsLaw D G 1).map pair = (replicaLaw D q).map Prod.snd from hPair a b hab,
          integral_map measurable_snd.aemeasurable (measurable_of_finite Pay).aestronglyMeasurable]
        rfl
  have hSite (y : Marked.RawSample ((D.N-1)+2) G.tree) :
      P (σ y) ≤ 4*(Pay (pair (p y))+err^3) := by
    let x := overlap D.N (p y a) (p y b)-expectedSelfOverlap D q
    have h₁ : |sourceDefect D q (σ y a) (σ y b)-x| ≤ err := by
      unfold sourceDefect x
      rw [hμ, sub_sub_sub_cancel_right]
      change |sourceRestOverlap D (σ y a) (σ y b) -
        overlap D.N (sourcePhysicalSpin D 1 (σ y a)) (sourcePhysicalSpin D 1 (σ y b))| ≤ err
      rw [← hOverlap (σ y a) (σ y b)]
      exact sourceRestOverlap_site_change D hN _ _
    have hErr : 0 ≤ err := div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have h₂ : |sourceDefect D q (σ y a) (σ y b)| ≤ |x|+err := by
      have he := abs_add_le (sourceDefect D q (σ y a) (σ y b)-x) x
      rw [sub_add_cancel,add_comm] at he
      exact he.trans (add_le_add_right h₁ _)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 3
    have h₄ := mul_nonneg (add_nonneg (abs_nonneg x) hErr) (sq_nonneg (|x|-err))
    change |sourceDefect D q (σ y a) (σ y b)|^3 ≤ 4*(|x|^3+err^3)
    apply h₃.trans
    nlinarith only [h₄]
  have hPhysical : originalTestValue D ζ' H.original P ≤ 4*pairCubePrice D q := by
    have hRead : Integrable (fun y => Pay (pair (p y))) R :=
      (integrable_map_measure (μ := R)
        (measurable_of_finite (fun v : Fin k → Configuration D.N => Pay (pair v))).aestronglyMeasurable
        mp.aemeasurable).1
        Integrable.of_finite
    have hConst : Integrable (fun _ => err^3) R := integrable_const _
    have hDom : Integrable (fun y => 4*(Pay (pair (p y))+err^3)) R :=
      (hRead.add hConst).const_mul (4:ℝ)
    change integral R (fun y => P (σ y)) ≤ _
    calc
      _ ≤ integral R (fun y => 4*(Pay (pair (p y))+err^3)) :=
        integral_mono_of_nonneg (.of_forall fun y => hP (σ y)) hDom (.of_forall hSite)
      _ = 4 * integral R (fun y => Pay (pair (p y)) + err^3) := integral_const_mul _ _
      _ = 4 * (integral R (fun y => Pay (pair (p y))) + integral R (fun _ => err^3)) :=
        congrArg (4 * ·) (integral_add hRead hConst)
      _ = 4 * (momentPower D q .overlap 3 + err^3) := by
        have hc : integral R (fun _ => err^3) = err^3 := by
          rw [integral_const]
          simp
        rw [hPay,hc]
      _ = _ := rfl
  change originalTestValue D ζ H.original P ≤ (4*Real.exp (2*C))*pairCubePrice D q
  exact hComparison.trans ((mul_le_mul_of_nonneg_left hPhysical (Real.exp_nonneg _)).trans_eq
    (by dsimp [C]; ring))

open private measurable_momentPower momentPower_bounds from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

theorem pairCubePrice_measurable (D : Trial) : Measurable (pairCubePrice D) :=
  (measurable_momentPower D .overlap 3).add_const _

theorem pairCubePrice_bounds (D : Trial) (hN : 2 ≤ D.N) (q : Level) :
    0 ≤ pairCubePrice D q ∧ pairCubePrice D q ≤ 9 := by
  obtain ⟨h₀,h₁⟩ := momentPower_bounds D q .overlap 3
  have hN' : (2:ℝ) ≤ D.N := by exact_mod_cast hN
  have hPos : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hE : 0 ≤ 2/(D.N:ℝ) := by positivity
  have hE' : 2/(D.N:ℝ) ≤ 1 := (div_le_iff₀ hPos).2 (by linarith)
  unfold pairCubePrice
  norm_num at h₁
  exact ⟨add_nonneg h₀ (pow_nonneg hE _),by linarith [pow_le_one₀ hE hE' (n := 3)]⟩

theorem actualRawPairCube_uniform (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters) (a b : Fin k) :
    let q := pairMeet H.original (a,b)
    originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ a) (σ b)|^3) ≤ 8 := by
  let q := pairMeet H.original (a,b)
  let G := H.original
  let R := rawLaw (twoProbeRow D ζ) G.level G.tree
  let _ : IsProbabilityMeasure R :=
    (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have h (σ τ : SourceSpin D) : |sourceDefect D q σ τ| ≤ 2 := by
    have hR : |sourceRestOverlap D σ τ| ≤ 1 :=
      abs_vectorOverlap_le_one (by omega : 0 < D.N-1) _ _
    have hM := extendedMean_mem_unit D q
    change |sourceRestOverlap D σ τ-extendedMean D q| ≤ _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hM.1]; linarith [hM.2])
  let σ := fun y : Marked.RawSample ((D.N-1)+2) G.tree =>
    fun i => spinAt (G.labels i) y.2
  change integral R (fun y => |sourceDefect D q (σ y a) (σ y b)|^3) ≤ _
  calc
    _ ≤ integral R (fun _ => (8:ℝ)) := integral_mono_of_nonneg
      (.of_forall fun _ => pow_nonneg (abs_nonneg _) _) (integrable_const _)
      (.of_forall fun y => (pow_le_pow_left₀ (abs_nonneg _) (h (σ y a) (σ y b)) 3).trans_eq (by norm_num))
    _ = _ := by simp

end
end SKSharp
