module
public import SX.Short.Statements.TwigCore

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace
open SKSharp.Twig SKSharp.Path

namespace SKSharp.Short.Proofs

private theorem twig_hN {f : Fixed} (b : Band f) : 2 ≤ b.D.N := by
  rw [b.hN]
  have hr := b.hr
  omega

private theorem twig_hρ {f : Fixed} (b : Band f) : 0 < b.D.ρ := b.ht.1

private theorem twig_pair_integral {f : Fixed} (b : Band f) (l : ℕ) (e : Arm l)
    (τ : Fin l → Level) (K : Weight b.D l) (hK : PastLaw b.D e τ K)
    (i : Fin l) (k : ℕ) :
    integrated K (fun _ y => |Y b.D τ i y|^k) = replicaMoment b.D (τ i) 1 k := by
  let pair : Record b.D l → Configuration b.D.N × Configuration b.D.N :=
    fun y => (y.1 (i,false),y.1 (i,true))
  let F : Configuration b.D.N × Configuration b.D.N → ℝ := fun z =>
    |(overlap b.D.N z.1 z.2 - expectedSelfOverlap b.D (τ i))|^k
  have hp : Measurable pair := measurable_of_finite pair
  calc
    integrated K (fun _ y => |Y b.D τ i y|^k)
        = ∫ ω, ∫ z, F z ∂((draw b.D (τ i) ω).prod (draw b.D (τ i) ω)) ∂Path.law b.D := by
          unfold integrated
          apply integral_congr_ae
          filter_upwards [hK.2.2] with ω hω
          rw [← integral_map hp.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
            hω.2.1 i]
    _ = ∫ ω, Path.sidePair b.D (τ i) 1 k ω ∂Path.law b.D := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [integral_prod F Integrable.of_finite]
          simp [Path.sidePair, F, div_one]
    _ = replicaMoment b.D (τ i) 1 k :=
          SKSharp.Energy.sidePair_integral_eq_replicaMoment b.D (twig_hN b) (twig_hρ b) (τ i) 1 k

private theorem twig_exterior_marginal {D : Trial} {l : ℕ} (e : Arm l) (τ : Fin l → Level)
    (K : Weight D l) (hK : PastLaw D e τ K) (j : Bool) (F : Point D → Configuration D.N → ℝ) :
    integrated K (fun ω y => F ω (y.2 j)) =
      ∫ ω, ∫ σ, F ω σ ∂draw D (τ e.slot) ω ∂Path.law D := by
  have hm : Measurable (fun y : Record D l => y.2 j) := measurable_of_finite _
  calc
    integrated K (fun ω y => F ω (y.2 j)) =
        ∫ ω, ∫ σ, F ω σ ∂draw D (τ e.slot) ω ∂Path.law D := by
      unfold integrated
      apply integral_congr_ae
      filter_upwards [hK.2.2] with ω hω
      rw [← integral_map hm.aemeasurable (measurable_of_finite (F ω)).aestronglyMeasurable,
        hω.1 j]

private theorem twig_overlap_comm (n : ℕ) (σ τ : Configuration n) :
    overlap n σ τ = overlap n τ σ := by
  simp only [overlap]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem twig_Xat_bound (D : Trial) (q p : Level) (z : Path.Branch D) :
    |Path.Xat D q p z| ≤ 2 := by
  have h : |⟪Path.unitSpin D z.2, Path.x D p z.1⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      (by rw [Path.unitSpin_norm D z.2, one_mul]; exact Path.meanNorm D p z.1)
  exact (abs_sub _ _).trans ((add_le_add h
    ((abs_of_nonneg (Path.mean01 D q).1).trans_le (Path.mean01 D q).2)).trans_eq (by norm_num))

private theorem twig_xat_integral (D : Trial) (hρ : 0 < D.ρ) (q p : Level)
    (σ : Configuration D.N) :
    (fun ω => ∫ τ, overlap D.N σ τ - expectedSelfOverlap D q ∂draw D p ω) =ᵐ[Path.law D]
      (fun ω => Path.Xat D q p (ω,σ)) := by
  filter_upwards [SKSharp.Energy.drawUnitSpin_eq_x D hρ p] with ω hω
  let v := Path.unitSpin D σ
  have hInner : (∫ τ, overlap D.N σ τ ∂draw D p ω) =
      ⟪v, ∫ τ, Path.unitSpin D τ ∂draw D p ω⟫_ℝ := by
    have hi := (innerSL ℝ v).integral_comp_comm (μ := draw D p ω)
      (φ := Path.unitSpin D) Integrable.of_finite
    calc
      (∫ τ, overlap D.N σ τ ∂draw D p ω) =
          ∫ τ, ⟪v, Path.unitSpin D τ⟫_ℝ ∂draw D p ω := by
            apply integral_congr_ae
            exact .of_forall fun τ => (Path.spin_overlap D σ τ).symm
      _ = ⟪v, ∫ τ, Path.unitSpin D τ ∂draw D p ω⟫_ℝ := hi
  have hSub : (∫ τ, overlap D.N σ τ - expectedSelfOverlap D q ∂draw D p ω) =
      (∫ τ, overlap D.N σ τ ∂draw D p ω) - expectedSelfOverlap D q := by
    rw [integral_sub Integrable.of_finite (integrable_const _)]
    simp
  have hEnd : ⟪v, ∫ τ, Path.unitSpin D τ ∂draw D p ω⟫_ℝ =
      ⟪v, Path.x D p ω⟫_ℝ := congrArg (fun u : Field D.N => ⟪v,u⟫_ℝ) hω
  simpa [Path.Xat, v] using hSub.trans (congrArg (fun x : ℝ => x - expectedSelfOverlap D q)
    (hInner.trans hEnd))

private theorem twig_projectedReplicaMoment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q p : Level) (hqp : q ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    (∫ z, |Path.Xat D q p z|^k ∂Path.branchLaw D q) ≤ Path.replicaMoment D q 1 k := by
  let F : Path.Branch D → ℝ := fun z => |Path.Xat D q p z|^k
  let R : Path.Branch D → ℝ := fun z =>
    Path.read D p (fun w => |overlap D.N z.2 w.2 - expectedSelfOverlap D q|^k) z.1
  let H : Path.Branch D → ℝ := fun z => |overlap D.N z.1.2 z.2 - expectedSelfOverlap D q|^k
  have hLaw : IsProbabilityMeasure (Path.law D) := by
    unfold Path.law
    infer_instance
  have hBranch : IsProbabilityMeasure (Path.branchLaw D q) := by
    unfold Path.branchLaw
    infer_instance
  have hFmeas : Measurable F := by
    have hx : Measurable (Path.x D p) :=
      (SKSharp.Energy.x_past D hN hρ p).mono (Path.pastLe hN hρ p) le_rfl
    have hu : Measurable (fun z : Path.Branch D => Path.unitSpin D z.2) :=
      (measurable_of_finite (Path.unitSpin D)).comp measurable_snd
    have hx' : Measurable (fun z : Path.Branch D => Path.x D p z.1) := hx.comp measurable_fst
    have hm : Measurable (Path.Xat D q p) :=
      (hu.inner (𝕜 := ℝ) hx').sub_const _
    exact hm.abs.pow_const k
  have hXatBound (z : Path.Branch D) : |Path.Xat D q p z| ≤ 2 :=
    twig_Xat_bound D q p z
  have hFbound (z : Path.Branch D) : ‖F z‖ ≤ (2:ℝ)^k := by
    change ‖|Path.Xat D q p z|^k‖ ≤ (2:ℝ)^k
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXatBound z) k
  have hFint : Integrable F (Path.branchLaw D q) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable ((2:ℝ)^k) (.of_forall hFbound)
  have hXatPast (σ : Configuration D.N) :
      Measurable[Path.past D p] (fun ω => Path.Xat D q p (ω,σ)) := by
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    exact ((measurable_const (a := Path.unitSpin D σ)).inner (𝕜 := ℝ)
      (SKSharp.Energy.x_past D hN hρ p)).sub_const _
  have hFsec (σ : Configuration D.N) :
      Measurable[Path.past D p] (fun ω => F (ω,σ)) := by
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    change Measurable[Path.past D p] (fun ω => |Path.Xat D q p (ω,σ)|^k)
    exact (hXatPast σ).abs.pow_const k
  have hFread : StronglyMeasurable[Path.past D p] (Path.read D q F) :=
    Path.read_known hN hρ hqp hFsec
  have hFreadInt : Integrable (Path.read D q F) (Path.law D) := by
    apply Integrable.of_bound (hFread.mono (Path.pastLe hN hρ p)).aestronglyMeasurable ((2:ℝ)^k)
    filter_upwards with ω
    simpa only [F, Path.read, probReal_univ, one_smul, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := draw D q ω) (.of_forall fun σ => by
        exact hFbound (ω,σ)))
  have hRsec (σ : Configuration D.N) :
      Measurable[Path.past D p] (fun ω => R (ω,σ)) := by
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    change Measurable[Path.past D p]
      (fun ω => Path.read D p (fun w => |overlap D.N σ w.2 - expectedSelfOverlap D q|^k) ω)
    have hs : StronglyMeasurable[Path.past D p]
        (Path.read D p (fun w => |overlap D.N σ w.2 - expectedSelfOverlap D q|^k)) :=
      Path.read_known hN hρ le_rfl (fun τ => by
        let _ : MeasurableSpace (Path.Point D) := Path.past D p
        change Measurable[Path.past D p]
          (fun _ : Path.Point D => |overlap D.N σ τ - expectedSelfOverlap D q|^k)
        exact measurable_const)
    exact hs.measurable
  have hRbound (z : Path.Branch D) : ‖R z‖ ≤ (2:ℝ)^k := by
    change ‖Path.read D p (fun w => |overlap D.N z.2 w.2 - expectedSelfOverlap D q|^k) z.1‖ ≤ _
    change ‖∫ τ, |overlap D.N z.2 τ - expectedSelfOverlap D q|^k ∂draw D p z.1‖ ≤ _
    have hg (τ : Configuration D.N) :
        ‖|overlap D.N z.2 τ - expectedSelfOverlap D q|^k‖ ≤ (2:ℝ)^k := by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      have ho : |overlap D.N z.2 τ| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize _ _
      have hm := Path.mean01 D q
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        ((add_le_add ho ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))) k
    have hnonneg : 0 ≤ ∫ τ, |overlap D.N z.2 τ - expectedSelfOverlap D q|^k
        ∂draw D p z.1 :=
      integral_nonneg fun τ => pow_nonneg (abs_nonneg _) _
    have hi := norm_integral_le_of_norm_le_const (μ := draw D p z.1) (.of_forall hg)
    rw [Real.norm_of_nonneg hnonneg] at hi
    rw [Real.norm_of_nonneg hnonneg]
    simpa only [probReal_univ, one_smul, mul_one] using hi
  have hRread : StronglyMeasurable[Path.past D p] (Path.read D q R) :=
    Path.read_known hN hρ hqp hRsec
  have hRreadInt : Integrable (Path.read D q R) (Path.law D) := by
    apply Integrable.of_bound (hRread.mono (Path.pastLe hN hρ p)).aestronglyMeasurable ((2:ℝ)^k)
    filter_upwards with ω
    simpa only [Path.read, probReal_univ, one_smul, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := draw D q ω) (.of_forall fun σ => hRbound (ω,σ)))
  have hMeansAll : ∀ᵐ ω ∂Path.law D, ∀ σ,
      (∫ τ, overlap D.N σ τ - expectedSelfOverlap D q ∂draw D p ω) =
        Path.Xat D q p (ω,σ) := by
    rw [ae_all_iff]
    intro σ
    exact twig_xat_integral D hρ q p σ
  have hPoint : ∀ᵐ ω ∂Path.law D, ∀ σ, F (ω,σ) ≤ R (ω,σ) := by
    filter_upwards [hMeansAll] with ω hmeans
    intro σ
    let g : Configuration D.N → ℝ := fun τ => overlap D.N σ τ - expectedSelfOverlap D q
    have hmean : (∫ τ, g τ ∂draw D p ω) = Path.Xat D q p (ω,σ) := by
      simpa [g] using hmeans σ
    have hprob : (draw D p ω).real Set.univ ≤ 1 := by simp
    have hj := SKSharp.MomentBound.jensen (χ := draw D p ω)
      (F := g) hprob Integrable.of_finite Integrable.of_finite (by omega : 0 < k)
    calc
      F (ω,σ) = |∫ τ, g τ ∂draw D p ω|^k := by rw [hmean]
      _ ≤ ∫ τ, |g τ|^k ∂draw D p ω := hj
      _ = R (ω,σ) := by rfl
  have hReadPoint : ∀ᵐ ω ∂Path.law D, Path.read D q F ω ≤ Path.read D q R ω := by
    filter_upwards [hPoint] with ω hω
    exact integral_mono Integrable.of_finite Integrable.of_finite hω
  have hComp : (∫ z, F z ∂Path.branchLaw D q) =
      ∫ ω, Path.read D q F ω ∂Path.law D := by
    rw [Path.branchLaw, Measure.integral_compProd hFint]
    simp only [Path.read]
  have hReadLe : (∫ z, F z ∂Path.branchLaw D q) ≤
      ∫ ω, Path.read D q R ω ∂Path.law D :=
    hComp.symm ▸ integral_mono_ae hFreadInt hRreadInt hReadPoint
  have hWeightR (σ : Configuration D.N) : Integrable
      (fun ω => Path.weight D q σ ω * R (ω,σ)) (Path.law D) := by
    have hRm : MemLp (fun ω => R (ω,σ)) ⊤ (Path.law D) :=
      MemLp.of_bound ((hRsec σ).mono (Path.pastLe hN hρ p) le_rfl).aestronglyMeasurable ((2:ℝ)^k)
        (.of_forall fun ω => hRbound (ω,σ))
    exact (Delay.bounded_mul (Path.weight_bound D q σ) hRm).integrable le_top
  have hWeightTerm (σ : Configuration D.N) : Integrable
      (fun ω => Path.weight D q σ ω * |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)
      (Path.law D) := by
    have hTm : MemLp (fun ω : Path.Point D => |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)
        ⊤ (Path.law D) := by
      have hm : Measurable (fun ω : Path.Point D =>
          |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k) :=
        (measurable_of_finite (fun τ : Configuration D.N =>
          |overlap D.N σ τ - expectedSelfOverlap D q|^k)).comp
          ((Path.measurable_sample D).snd)
      have hb (ω : Path.Point D) :
          ‖|overlap D.N σ ω.2 - expectedSelfOverlap D q|^k‖ ≤ (2:ℝ)^k := by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        have ho := abs_vectorOverlap_le_one D.positiveSize σ ω.2
        have hm := Path.mean01 D q
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          ((add_le_add ho ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))) k
      exact MemLp.of_bound hm.aestronglyMeasurable ((2:ℝ)^k) (.of_forall hb)
    exact (Delay.bounded_mul (Path.weight_bound D q σ) hTm).integrable le_top
  have hCE (σ : Configuration D.N) :
      (fun ω => R (ω,σ)) =ᵐ[Path.law D]
        (Path.law D)[(fun ω => |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)|Path.past D p] := by
    simpa [R, Path.read] using Path.draw_cond hN hρ p
      (fun τ => |overlap D.N σ τ - expectedSelfOverlap D q|^k)
  have hPull (σ : Configuration D.N) :
      (∫ ω, Path.weight D q σ ω * R (ω,σ) ∂Path.law D) =
        ∫ ω, Path.weight D q σ ω * |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k
          ∂Path.law D := by
    have hw := (Path.weight_known hN hρ q σ).mono (Path.pastMono D hqp)
    have ht : MemLp (fun ω : Path.Point D => |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)
        ⊤ (Path.law D) := by
      have hm : Measurable (fun ω : Path.Point D =>
          |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k) :=
        (measurable_of_finite (fun τ : Configuration D.N =>
          |overlap D.N σ τ - expectedSelfOverlap D q|^k)).comp
          ((Path.measurable_sample D).snd)
      have hb (ω : Path.Point D) :
          ‖|overlap D.N σ ω.2 - expectedSelfOverlap D q|^k‖ ≤ (2:ℝ)^k := by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        have ho := abs_vectorOverlap_le_one D.positiveSize σ ω.2
        have hm := Path.mean01 D q
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          ((add_le_add ho ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))) k
      exact MemLp.of_bound hm.aestronglyMeasurable ((2:ℝ)^k) (.of_forall hb)
    calc
      _ = ∫ ω, Path.weight D q σ ω *
          (Path.law D)[(fun ω => |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)|Path.past D p] ω
          ∂Path.law D := by
        have he : (fun ω => Path.weight D q σ ω * R (ω,σ)) =ᵐ[Path.law D]
            (fun ω => Path.weight D q σ ω *
              (Path.law D)[(fun ω => |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k)|Path.past D p] ω) :=
          (hCE σ).mono fun ω hω => congrArg (fun x : ℝ => Path.weight D q σ ω * x) hω
        exact integral_congr_ae he
      _ = _ := (Delay.pull (Path.pastLe hN hρ p) hw (Path.weight_bound D q σ) ht).symm
  have hReadSum : (∫ ω, Path.read D q R ω ∂Path.law D) =
      ∑ σ, ∫ ω, Path.weight D q σ ω * R (ω,σ) ∂Path.law D := by
    rw [show (fun ω => Path.read D q R ω) =
      fun ω => ∑ σ, Path.weight D q σ ω * R (ω,σ) from funext (Path.read_sum D q R)]
    exact integral_finsetSum _ (fun σ _ => hWeightR σ)
  have hTermSum : (∑ σ, ∫ ω, Path.weight D q σ ω *
      |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k ∂Path.law D) =
      ∫ ω, Path.read D q H ω ∂Path.law D := by
    symm
    rw [show (fun ω => Path.read D q H ω) =
      fun ω => ∑ σ, Path.weight D q σ ω * |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k
        from funext fun ω => by
          rw [Path.read_sum]
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          change |overlap D.N ω.2 σ - expectedSelfOverlap D q|^k =
            |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k
          rw [twig_overlap_comm]]
    rw [integral_finsetSum _ (fun σ _ => hWeightTerm σ)]
  have hHint : Integrable H (Path.branchLaw D q) := by
    have hHm : Measurable H := by
      let pair : Path.Branch D → Configuration D.N × Configuration D.N :=
        fun z => (z.1.2,z.2)
      have hp : Measurable pair :=
        ((Path.measurable_sample D).snd.comp measurable_fst).prodMk measurable_snd
      exact (((measurable_of_finite (fun z : Configuration D.N × Configuration D.N =>
        overlap D.N z.1 z.2)).comp hp).sub_const (expectedSelfOverlap D q)).abs.pow_const k
    have hb (z : Path.Branch D) : ‖H z‖ ≤ (2:ℝ)^k := by
      change ‖|overlap D.N z.1.2 z.2 - expectedSelfOverlap D q|^k‖ ≤ (2:ℝ)^k
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      have ho := abs_vectorOverlap_le_one D.positiveSize z.1.2 z.2
      have hm := Path.mean01 D q
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        ((add_le_add ho ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))) k
    exact Integrable.of_bound hHm.aestronglyMeasurable ((2:ℝ)^k) (.of_forall hb)
  have hHcomp : (∫ ω, Path.read D q H ω ∂Path.law D) =
      ∫ z, H z ∂Path.branchLaw D q := by
    rw [Path.branchLaw, Measure.integral_compProd hHint]
    simp only [Path.read]
  have hReplica := Path.branch_replica hN hρ q
    (fun z : Configuration D.N × Configuration D.N =>
      |overlap D.N z.1 z.2 - expectedSelfOverlap D q|^k)
  have hFinal : (∫ z, H z ∂Path.branchLaw D q) = Path.replicaMoment D q 1 k := by
    change (∫ z, |overlap D.N z.1.2 z.2 - expectedSelfOverlap D q|^k
      ∂Path.branchLaw D q) = _
    rw [hReplica]
    simp [Path.replicaMoment, div_one]
  calc
    _ ≤ ∫ ω, Path.read D q R ω ∂Path.law D := hReadLe
    _ = ∑ σ, ∫ ω, Path.weight D q σ ω * R (ω,σ) ∂Path.law D := hReadSum
    _ = ∑ σ, ∫ ω, Path.weight D q σ ω *
        |overlap D.N σ ω.2 - expectedSelfOverlap D q|^k ∂Path.law D := by
          apply Finset.sum_congr rfl
          intro σ _
          exact hPull σ
    _ = ∫ ω, Path.read D q H ω ∂Path.law D := hTermSum
    _ = ∫ z, H z ∂Path.branchLaw D q := hHcomp
    _ = Path.replicaMoment D q 1 k := hFinal

public theorem TwigPruned : SKSharp.Twig.PrunedStatement := by
  intro f b l e τ K hK k hk
  refine ⟨?_, ?_⟩
  · intro i
    exact twig_pair_integral b l e τ K hK i k
  · intro p hp j
    let q := τ e.slot
    have hproj := twig_projectedReplicaMoment b.D (twig_hN b) (twig_hρ b) q p hp k hk
    let F : Path.Branch b.D → ℝ := fun z => |Path.Xat b.D q p z|^k
    have hFM : Measurable F := by
      have hx : Measurable (Path.x b.D p) :=
        (SKSharp.Energy.x_past b.D (twig_hN b) (twig_hρ b) p).mono
          (Path.pastLe (twig_hN b) (twig_hρ b) p) le_rfl
      have hu : Measurable (fun z : Path.Branch b.D => Path.unitSpin b.D z.2) :=
        (measurable_of_finite (Path.unitSpin b.D)).comp measurable_snd
      have hx' : Measurable (fun z : Path.Branch b.D => Path.x b.D p z.1) := hx.comp measurable_fst
      have hm : Measurable (Path.Xat b.D q p) := (hu.inner (𝕜 := ℝ) hx').sub_const _
      exact hm.abs.pow_const k
    have hFb (z : Path.Branch b.D) : ‖F z‖ ≤ (2:ℝ)^k := by
      change ‖|Path.Xat b.D q p z|^k‖ ≤ (2:ℝ)^k
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (twig_Xat_bound b.D q p z) k
    have hFi : Integrable F (Path.branchLaw b.D q) :=
      Integrable.of_bound hFM.aestronglyMeasurable ((2:ℝ)^k) (.of_forall hFb)
    have hmarg := twig_exterior_marginal e τ K hK j (fun ω σ => |Path.Xat b.D q p (ω,σ)|^k)
    change integrated K (fun ω y => |Path.Xat b.D q p (ω,y.2 j)|^k) ≤ _
    calc
      integrated K (fun ω y => |Path.Xat b.D q p (ω,y.2 j)|^k)
          = ∫ ω, ∫ σ, |Path.Xat b.D q p (ω,σ)|^k ∂draw b.D q ω ∂Path.law b.D := hmarg
      _ = ∫ z, F z ∂Path.branchLaw b.D q := by
        symm
        rw [Path.branchLaw, Measure.integral_compProd hFi]
      _ ≤ Path.replicaMoment b.D q 1 k := hproj

end SKSharp.Short.Proofs
