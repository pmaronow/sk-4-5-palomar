module
public import SKUpper.Route.Marked.ThirdNativeRankOverlay
public import SKUpper.Definitions.Local.III.ActiveRow

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def moveRankPair {v k : ℕ} : WithinMove v k → ℝ × ℝ
  | .oldPair .. => (0,0)
  | .oldFresh _ b | .same b => (addressRank b,0)
  | .separate b c => (addressRank b,addressRank c)
  | .branch b w => (addressRank b,w)

def moveCDF {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : WithinMove v k → ℝ
  | .oldPair .. => 1
  | .oldFresh _ b | .branch b _ => addressCDF D T b
  | .separate b c => addressCDF D T b * addressCDF D T c
  | .same b => addressCDF D T b * cdf D (choiceAddress D T b).2

def occupiedMove {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : WithinMove v k → Prop
  | .oldPair .. => True
  | .oldFresh _ b | .same b => occupiedAddress D T b
  | .separate b c => occupiedAddress D T b ∧ occupiedAddress D T c
  | .branch b w => occupiedAddress D T b ∧ w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w

theorem within_integral_overlay {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : k ≤ 16)
    (F : WithinMove H.vertices k → ℝ) (g : ℝ × ℝ → ℝ) (gm : Measurable g)
    (gn : ∀ w, 0 ≤ g w) {M : ℝ} (bound : ∀ w, g w ≤ M)
    (bd : ∀ u, occupiedMove D H.skeleton u → |moveCDF D H.skeleton u * F u| ≤ g (moveRankPair u)) :
    |withinMoveIntegral (D := D) H F| ≤ 2048 * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let T := H.skeleton
  let μ := overlayRanks D
  let ν := freeRanks D.s
  let ω := addressRankMeasure D T
  let _ := Marked.freeRanks_finite D
  let G (r : ℝ) := ∫ s, g (r,s) ∂μ
  let J := ∫ r, G r ∂μ
  have gInt {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ × ℝ) (hf : Measurable f)
      (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x => g (f x)) m :=
    Integrable.of_bound (gm.comp hf).aestronglyMeasurable M
      (.of_forall fun x => by rw [Real.norm_of_nonneg (gn _)]; exact bound _)
  have Gm : Measurable G := (gm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have Gn (r) : 0 ≤ G r := integral_nonneg fun s => gn _
  have Gbd (r) : G r ≤ μ.real univ * M :=
    (integral_mono (gInt (Prod.mk r) measurable_prodMk_left μ) (integrable_const M) (fun s => bound _)).trans_eq
      (by rw [integral_const,smul_eq_mul])
  have Gi (m : Measure ℝ) [IsFiniteMeasure m] : Integrable G m :=
    Integrable.of_bound Gm.aestronglyMeasurable _ (.of_forall fun r => by rw [Real.norm_of_nonneg (Gn _)]; exact Gbd r)
  have g0 (r) : g (r,0) ≤ G r := by
    dsimp only [G]
    rw [show μ = overlayRanks D from rfl,integral_overlayRanks (gInt (Prod.mk r) measurable_prodMk_left ν)]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => gn _)
  have G0 : G 0 ≤ J := by
    dsimp only [J]
    rw [show μ = overlayRanks D from rfl,integral_overlayRanks (Gi ν)]
    exact le_add_of_nonneg_right (integral_nonneg Gn)
  have Jn : 0 ≤ J := integral_nonneg Gn
  have valJ : (∫ w, g w ∂μ.prod μ) = J := integral_prod _ (gInt id measurable_id _)
  rw [show overlayRanks D = μ from rfl,valJ]
  have kk : (k:ℝ) ≤ 16 := by exact_mod_cast hk
  let fOld := fun i j : Fin k => if h : i ≠ j then F (.oldPair i j h) else 0
  have hOld : |∑ i : Fin k, ∑ j : Fin k, if i=j then 0 else fOld i j| ≤ 256*J := by
    have hi (i j : Fin k) : |if i=j then 0 else fOld i j| ≤ J := by
      by_cases e : i=j
      · simpa [e] using Jn
      · simpa [e,fOld,moveCDF,moveRankPair] using
          (bd (.oldPair i j e) trivial).trans ((g0 0).trans G0)
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => hi i j)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = (k:ℝ)^2*J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (16-(k:ℝ)),mul_nonneg (sub_nonneg.mpr kk) (show 0≤16+(k:ℝ) by positivity)]) Jn
  have hFr (i : Fin k) : |∫ b, F (.oldFresh i b) ∂ω| ≤ 16*J := by
    apply (address_integral_overlay D T _ G Gm (Gi ν) Gn (fun b hb =>
      (bd (.oldFresh i b) hb).trans (g0 _))).trans
    exact mul_le_mul_of_nonneg_right kk Jn
  have hFrAll : |∑ i, ∫ b, F (.oldFresh i b) ∂ω| ≤ 256*J := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hFr i).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right kk (by positivity : 0 ≤ 16*J)).trans_eq (by ring)
  have hSepInner (b) (hb : occupiedAddress D T b) :
      |addressCDF D T b * ∫ c, F (.separate b c) ∂ω| ≤ 16 * G (addressRank b) := by
    rw [← integral_const_mul]
    apply (address_integral_overlay D T _ (fun s => g (addressRank b,s)) (gm.comp measurable_prodMk_left)
      (gInt (Prod.mk _) measurable_prodMk_left ν) (fun s => gn _) ?_).trans (mul_le_mul_of_nonneg_right kk (Gn _))
    intro c hc
    have h := bd (.separate b c) ⟨hb,hc⟩
    simpa only [moveCDF,moveRankPair,mul_left_comm,mul_assoc] using h
  have hSep : |∫ b, ∫ c, F (.separate b c) ∂ω ∂ω| ≤ 256*J := by
    apply (address_integral_overlay D T _ (fun r => 16*G r) (measurable_const.mul Gm) ((Gi ν).const_mul _)
      (fun r => by positivity [Gn r]) hSepInner).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_right kk (by positivity : 0 ≤ 16*J)).trans_eq (by ring)
  have hSame : |∫ b, cdf D (choiceAddress D T b).2 * F (.same b) ∂ω| ≤ 16*J := by
    apply (address_integral_overlay D T _ G Gm (Gi ν) Gn ?_).trans (mul_le_mul_of_nonneg_right kk Jn)
    intro b hb
    simpa only [moveCDF,moveRankPair,mul_assoc] using (bd (.same b) hb).trans (g0 _)
  have hBranch : |∫ b, (∫ s in {s | (choiceAddress D T b).2 < freeQuantile D s}, F (.branch b s) ∂ν) ∂ω| ≤ 16*J := by
    apply (address_integral_overlay D T _ G Gm (Gi ν) Gn ?_).trans (mul_le_mul_of_nonneg_right kk Jn)
    intro b hb
    let S := {s | (choiceAddress D T b).2 < freeQuantile D s}
    have hS : MeasurableSet S := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi
    rw [← integral_const_mul,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (gInt (Prod.mk (addressRank b)) measurable_prodMk_left (ν.restrict S)) ?_).trans
    · exact (integral_mono_measure Measure.restrict_le_self (.of_forall fun s => gn _) (gInt (Prod.mk _) measurable_prodMk_left ν)).trans
        (by dsimp only [G]; rw [show μ = overlayRanks D from rfl,integral_overlayRanks (gInt (Prod.mk _) measurable_prodMk_left ν)]
            exact le_add_of_nonneg_left (gn _))
    · filter_upwards [ae_restrict_mem (μ := ν) hS,ae_restrict_of_ae (s := S)
        (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s)) measurableSet_Ioo)] with s hs hI
      simpa only [Real.norm_eq_abs,moveCDF,moveRankPair,T] using bd (.branch b s) ⟨hb,hI,hs⟩
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  simp only [integral_zero,mul_zero,add_zero]
  have tri (o a b c d : ℝ) : |o-2*a+b+c+d| ≤ |o|+2*|a|+|b|+|c|+|d| := by
    have hx := abs_sub o (2*a)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    linarith only [hx,abs_add_le (o-2*a) b,abs_add_le (o-2*a+b) c,abs_add_le (o-2*a+b+c) d]
  apply (tri ..).trans
  linarith only [hOld,hFrAll,hSep,hSame,hBranch,Jn]

end SKUpper.Route.MarkedHeat.ThirdNative
