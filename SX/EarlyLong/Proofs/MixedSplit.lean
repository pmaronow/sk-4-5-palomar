module
public import SX.EarlyLong.Statements.Mixed
public import ShortThermalPath
public import ShortThermalTrace
public import ShortThermalEarlyRead
public import ShortThermalReassembly
public import MovingNorm
public import Release

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory SKUpper

private theorem ms_mean_centeredSelf (D : Trial) (p : Level) :
    (∫ ω, SKUpper.centeredSelf D p ω ∂Path.law D) = 0 := by
  have hint : Integrable (fun ω : Path.Point D => SKUpper.centeredSelf D p ω) (Path.law D) :=
    (Thermal.centeredSelf_memLp D p 2).integrable (by norm_num)
  have h3 : (∫ ω, ‖Path.x D p ω‖ ^ 2 ∂Path.law D) =
      ∫ ω, (SKUpper.centeredSelf D p ω + SKUpper.expectedSelfOverlap D p) ∂Path.law D :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      show ‖Path.x D p ω‖ ^ 2 = SKUpper.centeredSelf D p ω + SKUpper.expectedSelfOverlap D p
      have e := Thermal.centeredSelf_eq_inner D p ω
      rw [real_inner_self_eq_norm_sq] at e
      linarith)
  have hm := Thermal.meanSize_eq_native D p
  unfold Thermal.meanSize at hm
  rw [integral_add hint (integrable_const _), integral_const] at h3
  rw [h3] at hm
  simp only [probReal_univ, one_smul] at hm
  linarith

private theorem ms_projected_eq (s : SKSharp.EL.Site) (t : Option Level) (p : Level) :
    SKSharp.EL.projected s t p = SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) := by
  have hf : SKSharp.longCenteredTest s.D (fun _ x _ => x) (p, p) =
      fun ω => SKUpper.centeredSelf s.D p ω := by
    funext ω
    simp only [SKSharp.longCenteredTest, ms_mean_centeredSelf s.D p, sub_zero]
  cases t with
  | none => exact hf
  | some y =>
    show (Path.law s.D)[SKSharp.longCenteredTest s.D (fun _ x _ => x) (p, p) | Path.past s.D y] =
      (Path.law s.D)[fun ω => SKUpper.centeredSelf s.D p ω | Path.past s.D y]
    exact congrArg (fun g => (Path.law s.D)[g | Path.past s.D y]) hf

private theorem ms_pathPair_false (s : SKSharp.EL.Site) (t : Option Level) (p z : Level) :
    SKSharp.EL.pathPair s t false p z =
      ∫ ω, SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
        SKUpper.centeredSelf s.D z ω ∂Path.law s.D := by
  unfold SKSharp.EL.pathPair
  rw [ms_projected_eq s t p]
  simp [SKSharp.longFreshObservation]

private theorem ms_pathPair_true (s : SKSharp.EL.Site) (t : Option Level) (p z : Level) :
    SKSharp.EL.pathPair s t true p z =
      ∫ ω, SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
        Thermal.longitudinalResidual s.D z ω ∂Path.law s.D := by
  unfold SKSharp.EL.pathPair
  rw [ms_projected_eq s t p]
  simp [SKSharp.longFreshObservation]

private theorem ms_project_memLp (s : SKSharp.EL.Site) (t : Option Level)
    {f : Path.Point s.D → ℝ} (hf : MemLp f 2 (Path.law s.D)) :
    MemLp (SKSharp.EL.project s t f) 2 (Path.law s.D) := by
  cases t with
  | none => exact hf
  | some y => exact hf.condExp (by norm_num)

private theorem ms_project_add (s : SKSharp.EL.Site) (t : Option Level)
    {f g : Path.Point s.D → ℝ} (hf : Integrable f (Path.law s.D))
    (hg : Integrable g (Path.law s.D)) :
    SKSharp.EL.project s t (fun ω => f ω + g ω) =ᵐ[Path.law s.D]
      fun ω => SKSharp.EL.project s t f ω + SKSharp.EL.project s t g ω := by
  cases t with
  | none => exact Filter.Eventually.of_forall fun _ => rfl
  | some y => exact condExp_add hf hg (Path.past s.D y)

private theorem ms_integral_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a₁ a₂ b₁ b₂ : Ω → ℝ}
    (h11 : Integrable (fun ω => a₁ ω * b₁ ω) μ) (h12 : Integrable (fun ω => a₁ ω * b₂ ω) μ)
    (h21 : Integrable (fun ω => a₂ ω * b₁ ω) μ) (h22 : Integrable (fun ω => a₂ ω * b₂ ω) μ) :
    (∫ ω, (a₁ ω + a₂ ω) * (b₁ ω + b₂ ω) ∂μ) =
      (∫ ω, a₁ ω * b₁ ω ∂μ) + (∫ ω, a₁ ω * b₂ ω ∂μ) + (∫ ω, a₂ ω * b₁ ω ∂μ) +
        (∫ ω, a₂ ω * b₂ ω ∂μ) := by
  have hexp : (fun ω => (a₁ ω + a₂ ω) * (b₁ ω + b₂ ω)) =
      fun ω => ((a₁ ω * b₁ ω + a₁ ω * b₂ ω) + a₂ ω * b₁ ω) + a₂ ω * b₂ ω := by
    funext ω
    ring
  have i1 : Integrable (fun ω => a₁ ω * b₁ ω + a₁ ω * b₂ ω) μ := h11.add h12
  have i2 : Integrable (fun ω => (a₁ ω * b₁ ω + a₁ ω * b₂ ω) + a₂ ω * b₁ ω) μ := i1.add h21
  rw [hexp, integral_add i2 h22, integral_add i1 h21, integral_add h11 h12]

private theorem ms_armProduct_expand (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (t : Option Level) (p z : Level) :
    SKSharp.EL.armProduct s t p z =
      (∫ ω, SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
        SKUpper.centeredSelf s.D z ω ∂Path.law s.D) +
      (∫ ω, SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
        Thermal.longitudinalResidual s.D z ω ∂Path.law s.D) +
      (∫ ω, SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω *
        SKUpper.centeredSelf s.D z ω ∂Path.law s.D) +
      (∫ ω, SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω *
        Thermal.longitudinalResidual s.D z ω ∂Path.law s.D) := by
  have hB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D p 2
  have hX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht p p 2
  have hZB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D z ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D z 2
  have hZX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D z ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht z z 2
  have hsplit : SKSharp.EL.project s t (SKSharp.EL.arm s p) =ᵐ[Path.law s.D]
      fun ω => SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω +
        SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω :=
    ms_project_add s t (hB.integrable (by norm_num)) (hX.integrable (by norm_num))
  have hPB := ms_project_memLp s t hB
  have hPX := ms_project_memLp s t hX
  have hcongr : SKSharp.EL.armProduct s t p z =
      ∫ ω, (SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω +
        SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω) *
        (SKUpper.centeredSelf s.D z ω + Thermal.longitudinalResidual s.D z ω) ∂Path.law s.D := by
    unfold SKSharp.EL.armProduct
    apply integral_congr_ae
    filter_upwards [hsplit] with ω hω
    exact congrArg (· * SKSharp.EL.arm s z ω) hω
  have h11 : Integrable (fun ω => SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
      SKUpper.centeredSelf s.D z ω) (Path.law s.D) := hPB.integrable_mul hZB
  have h12 : Integrable (fun ω => SKSharp.EL.project s t (fun ω => SKUpper.centeredSelf s.D p ω) ω *
      Thermal.longitudinalResidual s.D z ω) (Path.law s.D) := hPB.integrable_mul hZX
  have h21 : Integrable (fun ω => SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω *
      SKUpper.centeredSelf s.D z ω) (Path.law s.D) := hPX.integrable_mul hZB
  have h22 : Integrable (fun ω => SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω *
      Thermal.longitudinalResidual s.D z ω) (Path.law s.D) := hPX.integrable_mul hZX
  rw [hcongr, ms_integral_four h11 h12 h21 h22]

private theorem ms_fixed_difference (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (t : Option Level) (p z : Level) :
    SKSharp.EL.Cut.difference s (.fixed t) p z =
      ∫ ω, SKSharp.EL.Cut.residual s (.fixed t) p ω *
        Thermal.longitudinalResidual s.D z ω ∂Path.law s.D := by
  have hmain : SKSharp.EL.Cut.main s (.fixed t) p z =
      SKSharp.EL.pathPair s t false p z + SKSharp.EL.pathPair s t true p z := rfl
  have hcross : SKSharp.EL.Cut.cross s (.fixed t) p z =
      ∫ ω, SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω *
        SKUpper.centeredSelf s.D z ω ∂Path.law s.D := rfl
  have hres : SKSharp.EL.Cut.residual s (.fixed t) p =
      SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) := rfl
  have harm : SKSharp.EL.armProduct s (SKSharp.EL.Cut.time (.fixed t) p z) p z =
      SKSharp.EL.armProduct s t p z := rfl
  unfold SKSharp.EL.Cut.difference
  rw [harm, hmain, hcross, ms_armProduct_expand s hN ht t p z, ms_pathPair_false,
    ms_pathPair_true, hres]
  ring

private theorem ms_pivot_difference (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (p z : Level) : SKSharp.EL.Cut.difference s .pivot p z = 0 := by
  have hB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D p 2
  have hX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht p p 2
  have hZB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D z ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D z 2
  have hZX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D z ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht z z 2
  have hBi : Integrable (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω) (Path.law s.D) :=
    hB.integrable (by norm_num)
  have hXi : Integrable (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω)
      (Path.law s.D) :=
    hX.integrable (by norm_num)
  have hsplit : SKSharp.EL.project s (some p) (SKSharp.EL.arm s p) =ᵐ[Path.law s.D]
      fun ω => SKSharp.EL.project s (some p) (fun ω => SKUpper.centeredSelf s.D p ω) ω +
        SKSharp.EL.project s (some p) (fun ω => Thermal.longitudinalResidual s.D p ω) ω :=
    ms_project_add s (some p) hBi hXi
  have hB' : SKSharp.EL.project s (some p) (fun ω => SKUpper.centeredSelf s.D p ω) =
      fun ω => SKUpper.centeredSelf s.D p ω :=
    condExp_of_stronglyMeasurable (Path.pastLe hN ht p) (Thermal.centeredSelf_adapted hN ht p) hBi
  have hX' : SKSharp.EL.project s (some p) (fun ω => Thermal.longitudinalResidual s.D p ω) =ᵐ[Path.law s.D]
      (0 : Path.Point s.D → ℝ) :=
    Thermal.longitudinal_projection_zero hN ht p
  have hpiv : SKSharp.EL.project s (some p) (SKSharp.EL.arm s p) =ᵐ[Path.law s.D]
      fun ω => SKUpper.centeredSelf s.D p ω := by
    filter_upwards [hsplit, hX'] with ω h1 h2
    rw [h1, hB', h2]
    simp
  have hint : SKSharp.EL.armProduct s (some p) p z =
      (∫ ω, SKUpper.centeredSelf s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D) +
        ∫ ω, SKUpper.centeredSelf s.D p ω * Thermal.longitudinalResidual s.D z ω ∂Path.law s.D := by
    have i1 : Integrable (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω *
        SKUpper.centeredSelf s.D z ω) (Path.law s.D) := hB.integrable_mul hZB
    have i2 : Integrable (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω *
        Thermal.longitudinalResidual s.D z ω) (Path.law s.D) := hB.integrable_mul hZX
    rw [← integral_add i1 i2]
    unfold SKSharp.EL.armProduct
    apply integral_congr_ae
    filter_upwards [hpiv] with ω hω
    rw [hω]
    simp only [SKSharp.EL.arm, mul_add]
  have e1 : SKSharp.EL.pathPair s none false p z =
      ∫ ω, SKUpper.centeredSelf s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D :=
    ms_pathPair_false s none p z
  have e2 : SKSharp.EL.pathPair s none true p z =
      ∫ ω, SKUpper.centeredSelf s.D p ω * Thermal.longitudinalResidual s.D z ω ∂Path.law s.D :=
    ms_pathPair_true s none p z
  have e3 : SKSharp.EL.Cut.cross s .pivot p z = 0 := by
    simp [SKSharp.EL.Cut.cross, SKSharp.EL.Cut.residual]
  have hmain : SKSharp.EL.Cut.main s .pivot p z =
      SKSharp.EL.pathPair s none false p z + SKSharp.EL.pathPair s none true p z := rfl
  have harm : SKSharp.EL.armProduct s (SKSharp.EL.Cut.time .pivot p z) p z =
      SKSharp.EL.armProduct s (some p) p z := rfl
  unfold SKSharp.EL.Cut.difference
  rw [harm, hint, hmain, e1, e2, e3]
  ring

private theorem ms_fresh_difference (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (p z : Level) : SKSharp.EL.Cut.difference s .fresh p z = 0 := by
  have hB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D p 2
  have hX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht p p 2
  have hZB : MemLp (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D z ω) 2 (Path.law s.D) :=
    Thermal.centeredSelf_memLp s.D z 2
  have hZX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D z ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht z z 2
  have hA : MemLp (SKSharp.EL.arm s p) 2 (Path.law s.D) := hB.add hX
  have hAi : Integrable (SKSharp.EL.arm s p) (Path.law s.D) := hA.integrable (by norm_num)
  have hQ : MemLp (SKSharp.EL.project s (some z) (SKSharp.EL.arm s p)) 2 (Path.law s.D) :=
    ms_project_memLp s (some z) hA
  have hQm : StronglyMeasurable[Path.past s.D z]
      (SKSharp.EL.project s (some z) (SKSharp.EL.arm s p)) :=
    stronglyMeasurable_condExp
  have hQX0 : (∫ ω, SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
      Thermal.longitudinalResidual s.D z ω ∂Path.law s.D) = 0 :=
    Thermal.longitudinal_pair_adapted_zero hN ht hQm hQ
  have hQB : Integrable (fun ω => SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
      SKUpper.centeredSelf s.D z ω) (Path.law s.D) :=
    hQ.integrable_mul hZB
  have hQXi : Integrable (fun ω => SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
      Thermal.longitudinalResidual s.D z ω) (Path.law s.D) :=
    hQ.integrable_mul hZX
  have hBzA : Integrable ((fun ω : Path.Point s.D => SKUpper.centeredSelf s.D z ω) *
      SKSharp.EL.arm s p) (Path.law s.D) :=
    hZB.integrable_mul hA
  have hc := condExp_mul_of_stronglyMeasurable_left (Thermal.centeredSelf_adapted hN ht z) hBzA hAi
  have hcond : (fun ω => SKUpper.centeredSelf s.D z ω *
      SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω) =ᵐ[Path.law s.D]
      (Path.law s.D)[(fun ω : Path.Point s.D => SKUpper.centeredSelf s.D z ω) *
        SKSharp.EL.arm s p | Path.past s.D z] := by
    filter_upwards [hc] with ω hω
    exact hω.symm
  have hBQ : (∫ ω, SKUpper.centeredSelf s.D z ω *
      SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω ∂Path.law s.D) =
      ∫ ω, SKUpper.centeredSelf s.D z ω * SKSharp.EL.arm s p ω ∂Path.law s.D :=
    (integral_congr_ae hcond).trans (integral_condExp (Path.pastLe hN ht z))
  have e2 : (∫ ω, SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
      SKUpper.centeredSelf s.D z ω ∂Path.law s.D) =
      ∫ ω, SKUpper.centeredSelf s.D z ω * SKSharp.EL.arm s p ω ∂Path.law s.D := by
    rw [← hBQ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  have e3 : (∫ ω, SKUpper.centeredSelf s.D z ω * SKSharp.EL.arm s p ω ∂Path.law s.D) =
      (∫ ω, SKUpper.centeredSelf s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D) +
        ∫ ω, Thermal.longitudinalResidual s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D := by
    have i1 : Integrable (fun ω : Path.Point s.D => SKUpper.centeredSelf s.D p ω *
        SKUpper.centeredSelf s.D z ω) (Path.law s.D) := hB.integrable_mul hZB
    have i2 : Integrable (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω *
        SKUpper.centeredSelf s.D z ω) (Path.law s.D) := hX.integrable_mul hZB
    rw [← integral_add i1 i2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by simp only [SKSharp.EL.arm]; ring
  have hsplitQ : (fun ω => SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
      SKSharp.EL.arm s z ω) =
      fun ω => SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
        SKUpper.centeredSelf s.D z ω +
        SKSharp.EL.project s (some z) (SKSharp.EL.arm s p) ω *
          Thermal.longitudinalResidual s.D z ω := by
    funext ω
    simp only [SKSharp.EL.arm, mul_add]
  have hfreshA : SKSharp.EL.armProduct s (some z) p z =
      (∫ ω, SKUpper.centeredSelf s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D) +
        ∫ ω, Thermal.longitudinalResidual s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D := by
    unfold SKSharp.EL.armProduct
    rw [hsplitQ, integral_add hQB hQXi, hQX0, add_zero, e2, e3]
  have hmainF : SKSharp.EL.Cut.main s .fresh p z =
      ∫ ω, SKUpper.centeredSelf s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D := by
    show SKSharp.EL.pathPair s none false p z + 0 = _
    rw [add_zero]
    exact ms_pathPair_false s none p z
  have hcrossF : SKSharp.EL.Cut.cross s .fresh p z =
      ∫ ω, Thermal.longitudinalResidual s.D p ω * SKUpper.centeredSelf s.D z ω ∂Path.law s.D :=
    rfl
  have harmF : SKSharp.EL.armProduct s (SKSharp.EL.Cut.time .fresh p z) p z =
      SKSharp.EL.armProduct s (some z) p z := rfl
  unfold SKSharp.EL.Cut.difference
  rw [harmF, hfreshA, hmainF, hcrossF]
  ring

private theorem ms_long_sq_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    (∫ ω, (Thermal.longitudinalResidual D p ω) ^ 2 ∂Path.law D) ≤
      SKUpper.physicalThermalSquare D p := by
  have hlong : (∫ ω, (Thermal.longitudinalResidual D p ω) ^ 2 ∂Path.law D) =
      SKUpper.longitudinal D p :=
    Thermal.longitudinal_eq_native D p
  have hnn : 0 ≤ SKUpper.longitudinal D p := by
    rw [← hlong]
    exact integral_nonneg fun _ => sq_nonneg _
  have hEq : SKUpper.physicalThermalSquare D p =
      SKUpper.meanCovarianceSquare D p + 2 * SKUpper.longitudinal D p :=
    (SKSharp.native.thermal.1 D hN ht).2 p
  have hmc : 0 ≤ SKUpper.meanCovarianceSquare D p := (Thermal.traceChain D hN ht p).2.1
  rw [hlong, hEq]
  linarith

private theorem ms_phys_nonneg (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    0 ≤ SKUpper.physicalThermalSquare D p := by
  have h := (SKSharp.native.thermal.1 D hN ht).2 p
  have hmc := (Thermal.traceChain D hN ht p).2.1
  have hL := Thermal.native_longitudinal_nonneg D p
  linarith

private theorem ms_proj_sq_le (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (t : Option Level) (p : Level) :
    (∫ ω, (SKSharp.EL.project s t (fun ω => Thermal.longitudinalResidual s.D p ω) ω) ^ 2
        ∂Path.law s.D) ≤ SKUpper.physicalThermalSquare s.D p := by
  cases t with
  | none => exact ms_long_sq_le s.D hN ht p
  | some y =>
    have hcs := SKSharp.Moving.cond_square (m := Path.past s.D y) (Path.pastLe hN ht y)
      (memLp_const (1 : ℝ)) (Filter.Eventually.of_forall fun _ => by simp)
      stronglyMeasurable_const (Thermal.directionMemLp hN ht p p ⊤)
    simp only [one_mul] at hcs
    exact hcs.trans (ms_long_sq_le s.D hN ht p)

private theorem ms_pivot_case (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (p : Level) :
    Integrable (fun ω => (SKSharp.EL.Cut.residual s .pivot p ω) ^ 2) (Path.law s.D) ∧
      (∫ ω, (SKSharp.EL.Cut.residual s .pivot p ω) ^ 2 ∂Path.law s.D) ≤
        SKUpper.physicalThermalSquare s.D p ∧
      SKSharp.EL.ResidualIdentity s .pivot p := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SKSharp.EL.Cut.residual]
  · have h0 : (∫ ω, (SKSharp.EL.Cut.residual s .pivot p ω) ^ 2 ∂Path.law s.D) = 0 := by
      simp [SKSharp.EL.Cut.residual]
    rw [h0]
    exact ms_phys_nonneg s.D hN ht p
  · intro z
    exact ms_pivot_difference s hN ht p z

private theorem ms_fresh_case (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (p : Level) :
    Integrable (fun ω => (SKSharp.EL.Cut.residual s .fresh p ω) ^ 2) (Path.law s.D) ∧
      (∫ ω, (SKSharp.EL.Cut.residual s .fresh p ω) ^ 2 ∂Path.law s.D) ≤
        SKUpper.physicalThermalSquare s.D p ∧
      SKSharp.EL.ResidualIdentity s .fresh p := by
  refine ⟨(Thermal.directionMemLp hN ht p p 2).integrable_sq, ms_long_sq_le s.D hN ht p, ?_⟩
  intro z
  exact ms_fresh_difference s hN ht p z

private theorem ms_fixed_case (s : SKSharp.EL.Site) (hN : 2 ≤ s.D.N) (ht : 0 < s.D.ρ)
    (t : Option Level) (p : Level) :
    Integrable (fun ω => (SKSharp.EL.Cut.residual s (.fixed t) p ω) ^ 2) (Path.law s.D) ∧
      (∫ ω, (SKSharp.EL.Cut.residual s (.fixed t) p ω) ^ 2 ∂Path.law s.D) ≤
        SKUpper.physicalThermalSquare s.D p ∧
      SKSharp.EL.ResidualIdentity s (.fixed t) p := by
  have hX : MemLp (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) 2
      (Path.law s.D) :=
    Thermal.directionMemLp hN ht p p 2
  refine ⟨(ms_project_memLp s t hX).integrable_sq, ms_proj_sq_le s hN ht t p, ?_⟩
  intro z
  exact ms_fixed_difference s hN ht t p z

public theorem MixedSplit : SKSharp.EL.MixedSplitStatement := by
  intro s w p
  have hN : 2 ≤ s.D.N := by
    have h1 := s.hm
    have h2 := s.size
    omega
  have hρ : 0 < s.D.ρ := s.time.1
  cases w with
  | pivot => exact ms_pivot_case s hN hρ p
  | fresh => exact ms_fresh_case s hN hρ p
  | fixed t => exact ms_fixed_case s hN hρ t p

end SKSharp.EarlyLong.Proofs
