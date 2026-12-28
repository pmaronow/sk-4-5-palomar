module
public import EnergySubdividedRadius
public import FlankClosure

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {W G η v P C ξ : ℝ}

structure ChainGeometry (d : Flank.Chain D W G) (η v P C ξ : ℝ) : Prop where
  widthUnit : W ∈ Ioc (0:ℝ) 1
  cutoff : 0 < η
  lower : 0 < v
  tailNonneg : 0 ≤ P
  factorNonneg : 0 ≤ C
  gap : 0 < ξ
  leftNested : ∀ i, d.l (i+2) ≤ d.l (i+1)
  rightStrict : ∀ i, d.r (i+1) < d.r (i+2)
  cdf : ∀ i, v ≤ cdf D (d.l (i+1))
  tail : ∀ i q, q ∈ Icc (d.l (i+1)) (d.r (i+1)) → tailClock D η q ≤ P
  width : ∀ i, (d.r (i+1):ℝ)-d.l (i+1) ≤ C*W
  clock : ∀ i, ξ/(2:ℝ)^i ≤ elapsedClock D (d.r (i+1)) (d.r (i+2))*W^2

variable {d : Flank.Chain D W G}

def chainPrefactor (S v P C ξ : ℝ) (n : ℕ) : ℝ :=
  let k := (n:ℝ)+2
  S*(k/v)*(14+4*k+8640*k/ξ+8640*k^2*P^2*C/v)

theorem radiusEnergyPrice_geometric (D : Trial) (hρ : 0 < D.ρ) {v P C ξ : ℝ}
    (hv : 0 < v) (hC : 0 ≤ C) (hξ : 0 < ξ) (n i : ℕ) :
    radiusEnergyPrice D v P C (ξ/(2:ℝ)^i) n ≤ (2:ℝ)^i*radiusEnergyPrice D v P C ξ n := by
  let k := (n:ℝ)+2
  let X := 14+4*k+8640*k^2*P^2*C/v
  let T := 8640*k/ξ
  let r := (2:ℝ)^i
  let M := clockMass D.N D.β D.ρ
  have hM := clockMass_pos D hρ
  have r₀ : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hX : 0 ≤ X := by unfold X k; positivity
  have he : 8640*k/(ξ/r)=r*T := by unfold T; field_simp [hξ.ne',show r≠0 from ne_of_gt (zero_lt_one.trans_le r₀)]
  have hl : radiusEnergyPrice D v P C (ξ/r) n = k/(v*M)*(X+r*T) := by
    change k/(v*M)*(14+4*k+8640*k/(ξ/r)+8640*k^2*P^2*C/v) = _
    rw [he]
    unfold X
    ring
  have hr : radiusEnergyPrice D v P C ξ n = k/(v*M)*(X+T) := by unfold radiusEnergyPrice X T; ring
  rw [hl,hr,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := mul_le_mul_of_nonneg_right r₀ hX
  linarith only [h]

private theorem chainPrefactor_eq (D : Trial) (hρ : 0 < D.ρ) {S v P C ξ : ℝ} (hv : 0 < v) (n : ℕ) :
    S*radiusEnergyPrice D v P C ξ n = chainPrefactor S v P C ξ n/clockMass D.N D.β D.ρ := by
  unfold radiusEnergyPrice chainPrefactor
  field_simp [(clockMass_pos D hρ).ne',hv.ne']

private theorem ChainGeometry.combine (g : ChainGeometry d η v P C ξ) (n : ℕ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ i, MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
      (S*radiusEnergyPrice D v P C (ξ/(2:ℝ)^i) n*Flank.radius D W (n+2) (d.l (i+1)) (d.r (i+2)))) :
    ∀ i, MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
      ((chainPrefactor (4*S) v P C ξ n/clockMass D.N D.β D.ρ)*(2:ℝ)^i*d.sizeAt (n+2) (i+2)) := by
  intro i
  let a := d.l (i+1)
  let b := d.r (i+1)
  let t := d.r (i+2)
  let l := d.l (i+2)
  let r := (2:ℝ)^i
  let E := radiusEnergyPrice D v P C ξ n
  let E' := radiusEnergyPrice D v P C (ξ/r) n
  let A := Flank.radius D W (n+2) a t
  let B := Flank.radius D W (n+2) l t
  have hW := d.active.le
  have hN := (d.frame (i+1)).size
  have hρ := (d.frame (i+1)).active
  have hat : a ≤ t := (d.frame (i+1)).ordered.trans (g.rightStrict i).le
  have hA : 0 ≤ A := hW.trans (Flank.le_radius D W (n+2) a t)
  have hB : 0 ≤ B := hW.trans (Flank.le_radius D W (n+2) l t)
  have hE : 0 ≤ E := radiusEnergyPrice_nonneg D hρ g.lower g.factorNonneg g.gap n
  have hE' : E' ≤ r*E := radiusEnergyPrice_geometric D hρ g.lower g.factorNonneg g.gap n i
  have hR : A ≤ 4*B := LowerChain.radius_left_le D hN hρ hW (g.leftNested i) hat (by omega)
  refine (h i).enlarge ?_
  change S*E'*A ≤ (chainPrefactor (4*S) v P C ξ n/clockMass D.N D.β D.ρ)*r*B
  rw [← chainPrefactor_eq D hρ g.lower]
  calc
    _ ≤ S*(r*E)*A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE' hS) hA
    _ ≤ S*(r*E)*(4*B) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

theorem ChainGeometry.energy (g : ChainGeometry d η v P C ξ) (n : ℕ)
    (hNear : ∀ i, (D.profile.val : Measure Level).real (nearSupport η (d.l (i+1)) (d.r (i+1))) ≤
      v/(20*((n:ℝ)+2))) :
    ∀ i, MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
      ((chainPrefactor 4 v P C ξ n/clockMass D.N D.β D.ρ)*(2:ℝ)^i*d.sizeAt (n+2) (i+2)) := by
  have h := g.combine n (show 0 ≤ (1:ℝ) by norm_num) (fun i => by
    rw [one_mul]
    exact windowInnovation_radius D (d.frame (i+1)).size (d.frame (i+1)).active g.cutoff g.lower
      g.tailNonneg g.factorNonneg g.widthUnit (div_pos g.gap (by positivity)) (d.l (i+1)) (d.r (i+1)) (d.r (i+2))
      (d.frame (i+1)).ordered (g.rightStrict i) (g.cdf i) n (hNear i) (g.tail i) (g.width i) (g.clock i))
  simpa only [mul_one] using h

theorem ChainGeometry.energy_subdivision (g : ChainGeometry d η v P C ξ) (n : ℕ)
    (hNear : ∀ i, ∀ x ∈ Icc (d.l (i+1)) (d.r (i+1)), ∀ y ∈ Icc (d.l (i+1)) (d.r (i+1)),
       x≤y → (y:ℝ)-x≤η → (D.profile.val : Measure Level).real (nearSupport η x y) ≤ v/(20*((n:ℝ)+2))) :
    ∀ i, MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
      ((chainPrefactor (16*(1/η+1)) v P C ξ n/clockMass D.N D.β D.ρ)*(2:ℝ)^i*d.sizeAt (n+2) (i+2)) := by
  have hη := g.cutoff
  have h := g.combine n (show 0 ≤ 4*(1/η+1) by positivity) (fun i =>
    windowInnovation_radius_subdivision D (d.frame (i+1)).size (d.frame (i+1)).active g.cutoff g.lower
      g.tailNonneg g.factorNonneg g.widthUnit (div_pos g.gap (by positivity)) (d.l (i+1)) (d.r (i+1)) (d.r (i+2))
      (d.frame (i+1)).ordered (g.rightStrict i) (g.cdf i) n (hNear i) (g.tail i) (g.width i) (g.clock i))
  rw [show 4*(4*(1/η+1))=16*(1/η+1) by ring] at h
  exact h

def chainPrice (K H R V : ℝ) (n : ℕ) := (1+((n:ℝ)+2)^2)*4*K*H*R/V

theorem chainPrices_of_energy (d : Flank.Chain D W G) {K H R V : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 < V) (hScale : V ≤ clockMass D.N D.β D.ρ*W^3) (n : ℕ)
    (hK' : ∀ i, d.K i ≤ (K/W)*(2:ℝ)^i) (hH' : ∀ i, d.H i ≤ (H/W)*(2:ℝ)^i)
    (hEnergy : ∀ i, MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
      ((R/clockMass D.N D.β D.ρ)*(2:ℝ)^i*d.sizeAt (n+2) (i+2))) : d.Prices n (chainPrice K H R V n) := by
  let M := clockMass D.N D.β D.ρ
  let U := (1+((n:ℝ)+2)^2)*4*K*H*R
  have hU : 0 ≤ U := by unfold U; positivity
  have hM : 0 < M := clockMass_pos D (d.frame 0).active
  have hW : 0 < W := d.active
  apply d.prices (K:=K/W) (H:=H/W) (E:=R/M) (div_nonneg hU hV.le) hK' hH' _ hEnergy
  change (1+((n:ℝ)+2)^2)*(4*((K/W)*(H/W*(R/M)))) ≤ (U/V)*W
  have he : (1+((n:ℝ)+2)^2)*(4*((K/W)*(H/W*(R/M)))) = U/(M*W^2) := by
    unfold U
    field_simp [hW.ne',hM.ne']
  rw [he]
  apply (div_le_iff₀ (mul_pos hM (pow_pos hW 2))).mpr
  have hr : U/V*W*(M*W^2) = (U/V)*(M*W^3) := by ring
  rw [hr]
  exact (div_mul_cancel₀ U hV.ne').symm.le.trans (mul_le_mul_of_nonneg_left hScale (div_nonneg hU hV.le))

theorem ChainGeometry.prices (g : ChainGeometry d η v P C ξ) (n : ℕ) {K H V : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hV : 0 < V) (hScale : V ≤ clockMass D.N D.β D.ρ*W^3)
    (hK' : ∀ i, d.K i ≤ (K/W)*(2:ℝ)^i) (hH' : ∀ i, d.H i ≤ (H/W)*(2:ℝ)^i)
    (hNear : ∀ i, (D.profile.val : Measure Level).real (nearSupport η (d.l (i+1)) (d.r (i+1))) ≤
      v/(20*((n:ℝ)+2))) : d.Prices n (chainPrice K H (chainPrefactor 4 v P C ξ n) V n) := by
  have hR : 0 ≤ chainPrefactor 4 v P C ξ n := by
    have hv := g.lower
    have hC := g.factorNonneg
    have hξ := g.gap
    unfold chainPrefactor
    positivity
  exact chainPrices_of_energy d hK hH hR hV hScale n hK' hH' (g.energy n hNear)

theorem ChainGeometry.prices_subdivision (g : ChainGeometry d η v P C ξ) (n : ℕ) {K H V : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hV : 0 < V) (hScale : V ≤ clockMass D.N D.β D.ρ*W^3)
    (hK' : ∀ i, d.K i ≤ (K/W)*(2:ℝ)^i) (hH' : ∀ i, d.H i ≤ (H/W)*(2:ℝ)^i)
    (hNear : ∀ i, ∀ x ∈ Icc (d.l (i+1)) (d.r (i+1)), ∀ y ∈ Icc (d.l (i+1)) (d.r (i+1)),
       x≤y → (y:ℝ)-x≤η → (D.profile.val : Measure Level).real (nearSupport η x y) ≤ v/(20*((n:ℝ)+2))) :
    d.Prices n (chainPrice K H (chainPrefactor (16*(1/η+1)) v P C ξ n) V n) := by
  have hR : 0 ≤ chainPrefactor (16*(1/η+1)) v P C ξ n := by
    have hv := g.lower
    have hC := g.factorNonneg
    have hξ := g.gap
    have hη := g.cutoff
    unfold chainPrefactor
    positivity
  exact chainPrices_of_energy d hK hH hR hV hScale n hK' hH' (g.energy_subdivision n hNear)

end
end SKSharp.Energy
