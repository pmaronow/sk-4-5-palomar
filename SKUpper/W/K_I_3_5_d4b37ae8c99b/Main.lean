module
public import SKUpper.Statements.I.ScalarReferenceComparison

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace SKUpper

private theorem scalarCDF_l1_smoothing (μ ν : Paper.ParisiMeasure) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ p in (0 : ℝ)..1, |Paper.parisiCDF μ p - Paper.parisiCDF ν p|) ≤
      (2 / δ) * (∫ p in (0 : ℝ)..1,
        |∫ z in p..1, Paper.parisiCDF μ z - Paper.parisiCDF ν z|) + 3 * δ := by
  let f : ℝ → ℝ := fun p => Paper.parisiCDF μ p - Paper.parisiCDF ν p
  let g : ℝ → ℝ := fun p => ∫ z in p..1, f z
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact (Paper.parisiCDF_monotone μ).intervalIntegrable.sub
      (Paper.parisiCDF_monotone ν).intervalIntegrable
  have hgcont : Continuous g := by
    have hc := intervalIntegral.continuous_primitive (μ := volume) hf 1
    convert hc.neg using 1
    funext p
    change (∫ z in p..1, f z) = -(∫ z in 1..p, f z)
    exact intervalIntegral.integral_symm 1 p
  have hg (a b : ℝ) : IntervalIntegrable g volume a b :=
    hgcont.intervalIntegrable (μ := volume) a b
  have hFint (a b : ℝ) : IntervalIntegrable (Paper.parisiCDF μ) volume a b :=
    (Paper.parisiCDF_monotone μ).intervalIntegrable
  have hGint (a b : ℝ) : IntervalIntegrable (Paper.parisiCDF ν) volume a b :=
    (Paper.parisiCDF_monotone ν).intervalIntegrable
  have shiftInt (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume δ 1) :
      IntervalIntegrable (fun p => φ (p + δ)) volume 0 (1 - δ) := by
    simpa [sub_self] using hφ.comp_add_right δ
  have hfBound (p : ℝ) : |f p| ≤ 1 := by
    have hμ0 := Paper.parisiCDF_nonneg μ p
    have hμ1 := Paper.parisiCDF_le_one μ p
    have hν0 := Paper.parisiCDF_nonneg ν p
    have hν1 := Paper.parisiCDF_le_one ν p
    dsimp [f]
    rw [abs_le]
    constructor <;> linarith
  have hlocal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 - δ)) :
      δ * |f x| ≤ |g x - g (x + δ)| + δ *
        ((Paper.parisiCDF μ (x + δ) - Paper.parisiCDF μ x) +
          (Paper.parisiCDF ν (x + δ) - Paper.parisiCDF ν x)) := by
    have hxb : x + δ ≤ 1 := by linarith [hx.2]
    have hxa : x ≤ x + δ := by linarith
    let V := (Paper.parisiCDF μ (x + δ) - Paper.parisiCDF μ x) +
      (Paper.parisiCDF ν (x + δ) - Paper.parisiCDF ν x)
    have hV : 0 ≤ V := by
      dsimp [V]
      exact add_nonneg
        (sub_nonneg.mpr (Paper.parisiCDF_monotone μ hxa))
        (sub_nonneg.mpr (Paper.parisiCDF_monotone ν hxa))
    have hpoint (t : ℝ) (ht : t ∈ Icc x (x + δ)) : |f x - f t| ≤ V := by
      have hμlo := Paper.parisiCDF_monotone μ (show x ≤ t from ht.1)
      have hμhi := Paper.parisiCDF_monotone μ (show t ≤ x + δ from ht.2)
      have hνlo := Paper.parisiCDF_monotone ν (show x ≤ t from ht.1)
      have hνhi := Paper.parisiCDF_monotone ν (show t ≤ x + δ from ht.2)
      dsimp [f, V]
      rw [abs_le]
      constructor <;> nlinarith
    have hconst : IntervalIntegrable (fun _ : ℝ => f x) volume x (x + δ) :=
      intervalIntegrable_const
    have hdiff : IntervalIntegrable (fun t : ℝ => f x - f t) volume x (x + δ) :=
      hconst.sub (hf x (x + δ))
    have hnorm : |∫ t in x..(x + δ), (f x - f t)| ≤ δ * V := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x) (b := x + δ) (C := V) (f := fun t : ℝ => f x - f t) ?_
      · rw [Real.norm_eq_abs] at hh
        simpa [abs_of_pos hδ, hxa, sub_eq_add_neg, add_comm, mul_comm] using hh
      · intro t ht
        rw [Real.norm_eq_abs]
        apply hpoint t
        rw [uIoc_of_le hxa] at ht
        exact ⟨ht.1.le, ht.2⟩
    have hsub : (∫ t in x..(x + δ), (f x - f t)) =
        δ * f x - ∫ t in x..(x + δ), f t := by
      rw [intervalIntegral.integral_sub hconst (hf x (x + δ)), intervalIntegral.integral_const]
      ring
    have htri : |δ * f x| ≤ |∫ t in x..(x + δ), f t| + δ * V := by
      calc
        |δ * f x| = |(∫ t in x..(x + δ), f t) +
            (δ * f x - ∫ t in x..(x + δ), f t)| := by ring_nf
        _ ≤ |∫ t in x..(x + δ), f t| +
            |δ * f x - ∫ t in x..(x + δ), f t| := abs_add_le _ _
        _ ≤ _ := by rw [← hsub]; exact add_le_add_right hnorm _
    have hgi : (∫ t in x..(x + δ), f t) = g x - g (x + δ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf x (x + δ)) (hf (x + δ) 1)
      dsimp [g] at hadj ⊢
      linarith
    rw [abs_mul, abs_of_pos hδ, hgi] at htri
    exact htri
  have habsInt (a b : ℝ) : IntervalIntegrable (fun p => |f p|) volume a b :=
    (hf a b).abs
  have hlocalInt :
      δ * (∫ p in (0 : ℝ)..(1 - δ), |f p|) ≤
        (∫ p in (0 : ℝ)..(1 - δ), |g p - g (p + δ)|) +
          δ * (∫ p in (0 : ℝ)..(1 - δ),
            (Paper.parisiCDF μ (p + δ) - Paper.parisiCDF μ p) +
              (Paper.parisiCDF ν (p + δ) - Paper.parisiCDF ν p)) := by
    let Vfun : ℝ → ℝ := fun p =>
      (Paper.parisiCDF μ (p + δ) - Paper.parisiCDF μ p) +
        (Paper.parisiCDF ν (p + δ) - Paper.parisiCDF ν p)
    have hleftInt : IntervalIntegrable (fun p => δ * |f p|) volume 0 (1 - δ) :=
      (habsInt 0 (1 - δ)).const_mul δ
    have hdiffInt : IntervalIntegrable (fun p => |g p - g (p + δ)|) volume 0 (1 - δ) :=
      (((hg 0 (1 - δ)).sub (shiftInt g (hg δ 1))).abs)
    have hVint : IntervalIntegrable Vfun volume 0 (1 - δ) := by
      dsimp [Vfun]
      exact ((shiftInt (Paper.parisiCDF μ) (hFint δ 1)).sub (hFint 0 (1 - δ))).add
        ((shiftInt (Paper.parisiCDF ν) (hGint δ 1)).sub (hGint 0 (1 - δ)))
    have hrightInt : IntervalIntegrable (fun p => |g p - g (p + δ)| + δ * Vfun p)
        volume 0 (1 - δ) := hdiffInt.add (hVint.const_mul δ)
    have hmono := intervalIntegral.integral_mono_on
      (by linarith [hδ1] : (0 : ℝ) ≤ 1 - δ)
      hleftInt hrightInt (by
        intro p hp
        exact hlocal p hp)
    have hleft : (∫ p in (0 : ℝ)..(1 - δ), δ * |f p|) =
        δ * (∫ p in (0 : ℝ)..(1 - δ), |f p|) := by
      rw [intervalIntegral.integral_const_mul]
    have hright : (∫ p in (0 : ℝ)..(1 - δ),
        |g p - g (p + δ)| + δ *
          ((Paper.parisiCDF μ (p + δ) - Paper.parisiCDF μ p) +
            (Paper.parisiCDF ν (p + δ) - Paper.parisiCDF ν p))) =
        (∫ p in (0 : ℝ)..(1 - δ), |g p - g (p + δ)|) +
          δ * (∫ p in (0 : ℝ)..(1 - δ),
            (Paper.parisiCDF μ (p + δ) - Paper.parisiCDF μ p) +
              (Paper.parisiCDF ν (p + δ) - Paper.parisiCDF ν p)) := by
      change (∫ p in (0 : ℝ)..(1 - δ), |g p - g (p + δ)| + δ * Vfun p) = _
      rw [intervalIntegral.integral_add hdiffInt (hVint.const_mul δ),
        intervalIntegral.integral_const_mul]
    simpa [hleft, hright, Vfun] using hmono
  have hshift (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume 0 1) :
      (∫ p in (0 : ℝ)..(1 - δ), φ (p + δ)) = ∫ p in δ..1, φ p := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have hshiftG := hshift (fun p => |g p|) (hg 0 1).abs
  have hdiffBound :
      (∫ p in (0 : ℝ)..(1 - δ), |g p - g (p + δ)|) ≤
        2 * (∫ p in (0 : ℝ)..1, |g p|) := by
    calc
      _ ≤ (∫ p in (0 : ℝ)..(1 - δ), |g p|) +
          ∫ p in (0 : ℝ)..(1 - δ), |g (p + δ)| := by
        have hmono := intervalIntegral.integral_mono_on
          (by linarith [hδ1] : (0 : ℝ) ≤ 1 - δ)
          (((hg 0 (1 - δ)).sub (shiftInt g (hg δ 1))).abs)
          ((hg 0 (1 - δ)).abs.add
            ((shiftInt g (hg δ 1)).abs))
          (by
            intro p hp
            calc
              |g p - g (p + δ)| = |g p + -(g (p + δ))| := by rw [sub_eq_add_neg]
              _ ≤ |g p| + |-(g (p + δ))| := abs_add_le _ _
              _ = |g p| + |g (p + δ)| := by simp)
        rw [intervalIntegral.integral_add ((hg 0 (1 - δ)).abs)
          (((shiftInt g (hg δ 1)).abs))] at hmono
        exact hmono
      _ ≤ _ := by
        rw [hshiftG]
        have h₁ : (∫ p in (0 : ℝ)..(1 - δ), |g p|) ≤ ∫ p in (0 : ℝ)..1, |g p| := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            ((hg 0 (1 - δ)).abs) ((hg (1 - δ) 1).abs)
          have hnonneg : 0 ≤ ∫ p in (1 - δ)..1, |g p| :=
            intervalIntegral.integral_nonneg (f := fun p => |g p|) (μ := volume)
              (a := 1 - δ) (b := 1) (by linarith [hδ1]) (fun p _ => abs_nonneg (g p))
          rw [← hadd]
          exact le_add_of_nonneg_right hnonneg
        have h₂ : (∫ p in δ..1, |g p|) ≤ ∫ p in (0 : ℝ)..1, |g p| := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            ((hg 0 δ).abs) ((hg δ 1).abs)
          have hnonneg : 0 ≤ ∫ p in (0 : ℝ)..δ, |g p| :=
            intervalIntegral.integral_nonneg (f := fun p => |g p|) (μ := volume)
              (a := 0) (b := δ) (by linarith [hδ]) (fun p _ => abs_nonneg (g p))
          calc
            _ ≤ (∫ p in (0 : ℝ)..δ, |g p|) + ∫ p in δ..1, |g p| := by
              linarith [hnonneg]
            _ = ∫ p in (0 : ℝ)..1, |g p| := hadd
        linarith
  have hvarOne (ρ : Paper.ParisiMeasure) :
      (∫ p in (0 : ℝ)..(1 - δ),
        Paper.parisiCDF ρ (p + δ) - Paper.parisiCDF ρ p) ≤ δ := by
    have hρint (a b : ℝ) : IntervalIntegrable (Paper.parisiCDF ρ) volume a b :=
      (Paper.parisiCDF_monotone ρ).intervalIntegrable
    rw [intervalIntegral.integral_sub
      (shiftInt (Paper.parisiCDF ρ) (hρint δ 1))
      (hρint 0 (1 - δ)), hshift
      (Paper.parisiCDF ρ) (hρint 0 1)]
    have hu : (∫ p in δ..1, Paper.parisiCDF ρ p) ≤ 1 - δ := by
      calc
        _ ≤ ∫ p in δ..1, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (a := δ) (b := 1) hδ1
            (hρint δ 1) intervalIntegrable_const
          intro p hp
          exact Paper.parisiCDF_le_one ρ p
        _ = 1 - δ := by simp
    have hlow (a b : ℝ) (hab : a ≤ b) :
        0 ≤ ∫ p in a..b, Paper.parisiCDF ρ p :=
      intervalIntegral.integral_nonneg hab (fun p _ => Paper.parisiCDF_nonneg ρ p)
    by_cases hhalf : δ ≤ 1 / 2
    · have hmid1 := intervalIntegral.integral_add_adjacent_intervals
        (hρint δ (1 - δ)) (hρint (1 - δ) 1)
      have hmid2 := intervalIntegral.integral_add_adjacent_intervals
        (hρint 0 δ) (hρint δ (1 - δ))
      have htop : (∫ p in (1 - δ)..1, Paper.parisiCDF ρ p) ≤ δ := by
        calc
          _ ≤ ∫ p in (1 - δ)..1, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on (a := 1 - δ) (b := 1)
              (by linarith [hδ1]) (hρint (1 - δ) 1) intervalIntegrable_const
            intro p hp
            exact Paper.parisiCDF_le_one ρ p
          _ = δ := by simp
      have hbottom := hlow 0 δ hδ.le
      calc
        (∫ p in δ..1, Paper.parisiCDF ρ p) -
            ∫ p in (0 : ℝ)..(1 - δ), Paper.parisiCDF ρ p =
            ((∫ p in δ..(1 - δ), Paper.parisiCDF ρ p) +
              ∫ p in (1 - δ)..1, Paper.parisiCDF ρ p) -
            ((∫ p in (0 : ℝ)..δ, Paper.parisiCDF ρ p) +
              ∫ p in δ..(1 - δ), Paper.parisiCDF ρ p) := by
          rw [← hmid1, ← hmid2]
        _ ≤ δ := by linarith
    · have hhalf' : 1 - δ ≤ δ := by linarith
      have hlo := hlow 0 (1 - δ) (by linarith [hδ1])
      linarith
  have hvar :
      (∫ p in (0 : ℝ)..(1 - δ),
        (Paper.parisiCDF μ (p + δ) - Paper.parisiCDF μ p) +
          (Paper.parisiCDF ν (p + δ) - Paper.parisiCDF ν p)) ≤ 2 * δ := by
    rw [intervalIntegral.integral_add
      ((shiftInt (Paper.parisiCDF μ) (hFint δ 1)).sub (hFint 0 (1 - δ)))
      ((shiftInt (Paper.parisiCDF ν) (hGint δ 1)).sub (hGint 0 (1 - δ)))]
    have hh := add_le_add (hvarOne μ) (hvarOne ν)
    nlinarith [hh]
  have hsubinterval :
      (∫ p in (0 : ℝ)..(1 - δ), |f p|) ≤
        (2 / δ) * (∫ p in (0 : ℝ)..1, |g p|) + 2 * δ := by
    have hx := add_le_add hdiffBound
      (mul_le_mul_of_nonneg_left hvar hδ.le)
    have hh := hlocalInt.trans hx
    have hδpos : 0 < δ := hδ
    have hmul : δ * (∫ p in (0 : ℝ)..(1 - δ), |f p|) ≤
        2 * (∫ p in (0 : ℝ)..1, |g p|) + 2 * δ ^ 2 := by nlinarith
    calc
      _ = (δ * (∫ p in (0 : ℝ)..(1 - δ), |f p|)) / δ := by field_simp
      _ ≤ (2 * (∫ p in (0 : ℝ)..1, |g p|) + 2 * δ ^ 2) / δ :=
        div_le_div_of_nonneg_right hmul hδ.le
      _ = (2 / δ) * (∫ p in (0 : ℝ)..1, |g p|) + 2 * δ := by field_simp <;> ring
  have htail : (∫ p in (1 - δ)..1, |f p|) ≤ δ := by
    have hm := intervalIntegral.integral_mono_on (by linarith [hδ1])
      (habsInt (1 - δ) 1) intervalIntegrable_const (by intro p hp; exact hfBound p)
    calc
      _ ≤ ∫ p in (1 - δ)..1, (1 : ℝ) := hm
      _ = δ := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (habsInt 0 (1 - δ)) (habsInt (1 - δ) 1)
  rw [← hadd]
  linarith

theorem scalarReferenceComparisonReferenceRootWidth_of_deps :
    ScalarReferenceComparisonPrimitiveCoercivityStatement →
      ScalarReferenceComparisonReferenceRootWidthStatement := by
  intro hβCoerc β hβ
  obtain ⟨C₀, hC₀, hcoerc⟩ := hβCoerc β hβ
  let K := 2 * Real.sqrt C₀ + 4
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro μ
  let e := scalarExcess β μ
  let E := scalarReferencePrimitiveEnergy β μ
  have he : 0 ≤ e := by
    change 0 ≤ scalarExcess β μ
    rw [scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 μ)
  have hE : E ≤ C₀ * e := hcoerc μ
  have hEnonneg : 0 ≤ E := by
    dsimp [E, scalarReferencePrimitiveEnergy]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hfAll (a b : ℝ) : IntervalIntegrable (fun p =>
      Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p) volume a b :=
    (Paper.parisiCDF_monotone μ).intervalIntegrable.sub
      (Paper.parisiCDF_monotone (scalarReference β)).intervalIntegrable
  have hprimCont : Continuous (scalarReferencePrimitive β μ) := by
    have hc := intervalIntegral.continuous_primitive (μ := volume) hfAll 1
    convert hc.neg using 1
    funext p
    change (∫ z in p..1, Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) =
      -(∫ z in 1..p, Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
    exact intervalIntegral.integral_symm 1 p
  have hprimInt (a b : ℝ) :
      IntervalIntegrable (scalarReferencePrimitive β μ) volume a b :=
    hprimCont.intervalIntegrable (μ := volume) a b
  have hL1bound (s : ℝ) (hs : 0 < s) :
      (∫ p in (0 : ℝ)..1, |scalarReferencePrimitive β μ p|) ≤
        (E + s ^ 2) / (2 * s) := by
    have hpoint (p : ℝ) : 2 * s * |scalarReferencePrimitive β μ p| ≤
        scalarReferencePrimitive β μ p ^ 2 + s ^ 2 := by
      have := sq_nonneg (|scalarReferencePrimitive β μ p| - s)
      nlinarith [sq_abs (scalarReferencePrimitive β μ p)]
    have hsqCont : Continuous (fun p => scalarReferencePrimitive β μ p ^ 2) :=
      hprimCont.pow 2
    have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (((hprimInt 0 1).abs).const_mul (2 * s))
      ((hsqCont.intervalIntegrable (μ := volume) 0 1).add intervalIntegrable_const)
      (by intro p hp; exact hpoint p)
    have hsum :
        (∫ p in (0 : ℝ)..1, 2 * s * |scalarReferencePrimitive β μ p|) =
          2 * s * (∫ p in (0 : ℝ)..1, |scalarReferencePrimitive β μ p|) := by
      rw [intervalIntegral.integral_const_mul]
    have hsumR :
        (∫ p in (0 : ℝ)..1,
          scalarReferencePrimitive β μ p ^ 2 + s ^ 2) = E + s ^ 2 := by
      rw [intervalIntegral.integral_add
        (hsqCont.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const]
      simp [E, scalarReferencePrimitiveEnergy]
    rw [hsum, hsumR] at hi
    have hi' :
        (∫ p in (0 : ℝ)..1, |scalarReferencePrimitive β μ p|) * (2 * s) ≤ E + s ^ 2 := by
      nlinarith [hi]
    exact (le_div_iff₀ (by positivity : 0 < 2 * s)).2 hi'
  have htarget := scalarCDF_l1_smoothing μ (scalarReference β)
  by_cases he0 : e = 0
  · have hEz : E = 0 := by rw [he0, mul_zero] at hE; exact le_antisymm hE hEnonneg
    have hLzero : (∫ p in (0 : ℝ)..1,
        |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) = 0 := by
      apply le_antisymm
      · have hsmall (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
            (∫ p in (0 : ℝ)..1,
              |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤ 4 * δ := by
          have hs : 0 < (δ ^ 2 : ℝ) := pow_pos hδ _
          have hsm := htarget δ hδ hδ1
          have hli := hL1bound (δ ^ 2) (by positivity)
          rw [hEz] at hli
          have hsm' :
              (∫ p in (0 : ℝ)..1,
                |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤
                (2 / δ) * (∫ p in (0 : ℝ)..1, |scalarReferencePrimitive β μ p|) + 3 * δ := by
            simpa only [scalarReferencePrimitive] using hsm
          have hli' : (∫ p in (0 : ℝ)..1,
              |scalarReferencePrimitive β μ p|) ≤ δ ^ 2 / 2 := by
            have hd : δ ^ 2 ≠ 0 := ne_of_gt hs
            have heq : (0 + (δ ^ 2) ^ 2) / (2 * δ ^ 2) = δ ^ 2 / 2 := by
              field_simp <;> ring
            rw [heq] at hli
            exact hli
          have hcoef : 0 ≤ 2 / δ := by positivity
          have hsm2 := hsm'.trans (add_le_add
            (mul_le_mul_of_nonneg_left hli' hcoef) (le_of_eq rfl))
          have heq : (2 / δ) * (δ ^ 2 / 2) = δ := by
            field_simp <;> ring
          rw [heq] at hsm2
          nlinarith
        refine le_of_forall_pos_le_add ?_
        intro ε hε
        have hh := hsmall (min (ε / 4) 1) (lt_min (by positivity) zero_lt_one)
          (min_le_right _ _)
        have hminle : min (ε / 4) 1 ≤ ε / 4 := min_le_left _ _
        nlinarith [hh, hminle]
      · exact intervalIntegral.integral_nonneg
          (f := fun p => |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|)
          (μ := volume) (a := 0) (b := 1) (by norm_num) (fun p _ => abs_nonneg _)
    simpa [e, he0] using (le_of_eq hLzero)
  · have hepos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
    by_cases helarge : 1 ≤ e
    · have hfBound (p : ℝ) :
          |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Paper.parisiCDF_nonneg μ p,
          Paper.parisiCDF_nonneg (scalarReference β) p,
          Paper.parisiCDF_le_one μ p, Paper.parisiCDF_le_one (scalarReference β) p]
      have hi : (∫ p in (0 : ℝ)..1,
          |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤ 1 := by
        calc
          _ ≤ ∫ p in (0 : ℝ)..1, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
              (by norm_num) ((Paper.parisiCDF_monotone μ).intervalIntegrable.sub
                (Paper.parisiCDF_monotone (scalarReference β)).intervalIntegrable).abs
              intervalIntegrable_const
            intro p hp
            exact hfBound p
          _ = 1 := by simp
      have hpw : 1 ≤ e ^ (1 / 4 : ℝ) := by
        exact Real.one_le_rpow helarge (by norm_num)
      have hK : 1 ≤ K := by dsimp [K]; nlinarith [Real.sqrt_nonneg C₀]
      exact hi.trans (by nlinarith [hK, hpw])
    · have heless : e < 1 := lt_of_not_ge helarge
      let δ := e ^ (1 / 4 : ℝ)
      let s := Real.sqrt (C₀ * e)
      have hδpos : 0 < δ := Real.rpow_pos_of_pos hepos _
      have hδ1 : δ ≤ 1 := by
        dsimp [δ]
        exact Real.rpow_le_one hepos.le heless.le (by norm_num)
      have hspos : 0 < s := Real.sqrt_pos.2 (mul_pos hC₀ hepos)
      have hs_sq : s ^ 2 = C₀ * e := Real.sq_sqrt (mul_nonneg hC₀.le he)
      have hli := hL1bound s hspos
      have hli' : (∫ p in (0 : ℝ)..1,
          |scalarReferencePrimitive β μ p|) ≤ s := by
        rw [hs_sq] at hli
        have hE' : E ≤ s ^ 2 := by rw [hs_sq]; exact hE
        apply (le_div_iff₀ (by positivity : 0 < 2 * s)).1 at hli
        nlinarith
      have hsm := htarget δ hδpos hδ1
      have hpow : δ ^ 2 = Real.sqrt e := by
        dsimp [δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul he, Real.sqrt_eq_rpow]
        congr 1 <;> norm_num
      have hs_eq : s = Real.sqrt C₀ * δ ^ 2 := by
        dsimp [s]
        rw [Real.sqrt_mul hC₀.le, hpow]
      have hres :
          (∫ p in (0 : ℝ)..1,
            |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤ K * δ := by
        have hsm' :
            (∫ p in (0 : ℝ)..1,
              |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤
              (2 / δ) * (∫ p in (0 : ℝ)..1, |scalarReferencePrimitive β μ p|) + 3 * δ := by
          simpa only [scalarReferencePrimitive] using hsm
        have hcoef : 0 ≤ 2 / δ := by positivity
        have hsm'' := hsm'.trans (add_le_add
          (mul_le_mul_of_nonneg_left hli' hcoef) (le_of_eq rfl))
        rw [hs_eq] at hsm''
        dsimp [K]
        have heq : (2 / δ) * (Real.sqrt C₀ * δ ^ 2) + 3 * δ =
            (2 * Real.sqrt C₀ + 3) * δ := by
          field_simp <;> ring
        rw [heq] at hsm''
        have hδnonneg : 0 ≤ δ := hδpos.le
        nlinarith [hsm'']
      simpa [e, δ] using hres

end SKUpper
