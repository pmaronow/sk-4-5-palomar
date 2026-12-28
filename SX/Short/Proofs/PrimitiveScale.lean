module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

private theorem nat_le_two_pow_real (x : ℕ) : (x:ℝ) ≤ (2:ℝ)^x := by
  induction x with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

private theorem nat_pow_le_two_pow (x k : ℕ) : (x:ℝ)^k ≤ (2:ℝ)^(x*k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg x) (nat_le_two_pow_real x) k

private theorem numeric_bound (β2 E C4 : ℝ) (hE : 1 ≤ E) (hC4 : 0 ≤ C4) (hβ2 : 0 ≤ β2) :
    ∃ k : ℕ, ∀ x : ℕ, 1 ≤ x → ∀ (s : ℝ) (Ln : ℕ) (cB cM SM : ℝ),
      0 ≤ s → s ≤ 19*((x:ℕ):ℝ) → Ln ≤ 8 → 0 ≤ cB → cB ≤ 2^25 → 0 ≤ cM → cM ≤ C4 →
      0 ≤ SM → SM ≤ β2/2*(19*(x:ℝ))^4*E^(38*x+2) →
      (1+(1+s)*2)^Ln*cB ≤ (2:ℝ)^(k*x^2) ∧
      cB*((Ln:ℝ)*(1+s)*(1+(1+s)*2)^Ln) + (1+(1+s)*2)^Ln*cM*SM ≤ (2:ℝ)^(k*x^2) := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt E (by norm_num : (1:ℝ) < 2)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt
    (41^8*(2^25*160 + C4*(β2/2)*19^4) : ℝ) (by norm_num : (1:ℝ) < 2)
  refine ⟨e + 40*c + 12, ?_⟩
  intro x hx s Ln cB cM SM hs0 hsx hLn hcB0 hcB hcM0 hcM hSM0 hSM
  have hxr : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hLnR : (Ln:ℝ) ≤ 8 := by exact_mod_cast hLn
  have hLn0 : (0:ℝ) ≤ (Ln:ℝ) := Nat.cast_nonneg _
  have hb1 : (1:ℝ) ≤ 1+(1+s)*2 := by linarith
  have hbx : 1+(1+s)*2 ≤ 41*(x:ℝ) := by linarith
  have hM : (1+(1+s)*2)^Ln ≤ (41*(x:ℝ))^8 :=
    (pow_le_pow_right₀ hb1 hLn).trans (pow_le_pow_left₀ (by linarith) hbx 8)
  have hM0 : 0 ≤ (1+(1+s)*2)^Ln := pow_nonneg (by linarith) _
  have hY0 : 0 ≤ (41*(x:ℝ))^8 := by positivity
  have hP1 : 1 ≤ E^(38*x+2) := one_le_pow₀ hE
  have hP0 : 0 ≤ E^(38*x+2) := by linarith
  have hPle : E^(38*x+2) ≤ (2:ℝ)^(c*(38*x+2)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hc.le _
  have hC4Y : 0 ≤ C4*(β2/2)*19^4 := mul_nonneg (mul_nonneg hC4 (by linarith)) (by norm_num)
  have h25 : (2:ℝ)^25 ≤ 2^25*160 := by norm_num
  have hK25 : (2:ℝ)^25 ≤ 2^25*160 + C4*(β2/2)*19^4 := by linarith

  have hx8 : (x:ℝ)^8 ≤ (2:ℝ)^(x*8) := nat_pow_le_two_pow x 8
  have hpart1 : (1+(1+s)*2)^Ln*cB ≤ (2:ℝ)^(e + x*8) := by
    calc (1+(1+s)*2)^Ln*cB ≤ (41*(x:ℝ))^8 * 2^25 := mul_le_mul hM hcB hcB0 hY0
      _ = ((41:ℝ)^8*2^25) * (x:ℝ)^8 := by ring
      _ ≤ 2^e * 2^(x*8) := by
          apply mul_le_mul _ hx8 (by positivity) (by positivity)
          exact (mul_le_mul_of_nonneg_left hK25 (by norm_num)).trans he.le
      _ = (2:ℝ)^(e + x*8) := by ring
  have hy : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
  have hxy : x ≤ x^2 := by nlinarith
  have hexp1 : e + x*8 ≤ (e+40*c+12)*x^2 := by
    nlinarith [Nat.mul_le_mul_left e hy, Nat.mul_le_mul_left (40*c+12) hy, hxy]
  have hfin1 : (2:ℝ)^(e+x*8) ≤ (2:ℝ)^((e+40*c+12)*x^2) :=
    pow_le_pow_right₀ (by norm_num) hexp1

  have hXs : (Ln:ℝ)*(1+s) ≤ 160*(x:ℝ) := by
    have h1 : (Ln:ℝ)*(1+s) ≤ 8*(1+s) := mul_le_mul_of_nonneg_right hLnR (by linarith)
    linarith
  have hT1 : cB*((Ln:ℝ)*(1+s)*(1+(1+s)*2)^Ln) ≤ 2^25*(160*(x:ℝ)*(41*(x:ℝ))^8) := by
    apply mul_le_mul hcB (mul_le_mul hXs hM hM0 (by positivity))
      (mul_nonneg (mul_nonneg hLn0 (by linarith)) hM0) (by positivity)
  have hT2 : (1+(1+s)*2)^Ln*cM*SM ≤ (41*(x:ℝ))^8*C4*(β2/2*(19*(x:ℝ))^4*E^(38*x+2)) :=
    mul_le_mul (mul_le_mul hM hcM hcM0 hY0) hSM hSM0 (mul_nonneg hY0 hC4)
  have hsum : 2^25*(160*(x:ℝ)*(41*(x:ℝ))^8) + (41*(x:ℝ))^8*C4*(β2/2*(19*(x:ℝ))^4*E^(38*x+2))
      ≤ (41*(x:ℝ))^8*((2^25*160 + C4*(β2/2)*19^4)*(x:ℝ)^4*E^(38*x+2)) := by
    have hx4 : (x:ℝ) ≤ (x:ℝ)^4 := le_self_pow₀ hxr (by norm_num)
    have hx4P : (x:ℝ) ≤ (x:ℝ)^4*E^(38*x+2) := hx4.trans (le_mul_of_one_le_right (by positivity) hP1)
    have hdiff : (41*(x:ℝ))^8*((2^25*160 + C4*(β2/2)*19^4)*(x:ℝ)^4*E^(38*x+2))
        - (2^25*(160*(x:ℝ)*(41*(x:ℝ))^8) + (41*(x:ℝ))^8*C4*(β2/2*(19*(x:ℝ))^4*E^(38*x+2)))
        = (41*(x:ℝ))^8*2^25*160*((x:ℝ)^4*E^(38*x+2) - x) := by ring
    have hnn : 0 ≤ (41*(x:ℝ))^8*2^25*160*((x:ℝ)^4*E^(38*x+2) - x) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hrest : (41*(x:ℝ))^8*((2^25*160 + C4*(β2/2)*19^4)*(x:ℝ)^4*E^(38*x+2))
      ≤ (2:ℝ)^(e + x*12 + c*(38*x+2)) := by
    have hx12 : (x:ℝ)^12 ≤ (2:ℝ)^(x*12) := nat_pow_le_two_pow x 12
    have hKe : (41:ℝ)^8*(2^25*160 + C4*(β2/2)*19^4) ≤ 2^e := he.le
    calc (41*(x:ℝ))^8*((2^25*160 + C4*(β2/2)*19^4)*(x:ℝ)^4*E^(38*x+2))
        = ((41:ℝ)^8*(2^25*160 + C4*(β2/2)*19^4)) * (x:ℝ)^12 * E^(38*x+2) := by ring
      _ ≤ 2^e * 2^(x*12) * 2^(c*(38*x+2)) :=
          mul_le_mul (mul_le_mul hKe hx12 (by positivity) (by positivity)) hPle hP0 (by positivity)
      _ = (2:ℝ)^(e + x*12 + c*(38*x+2)) := by ring
  have hexp2 : e + x*12 + c*(38*x+2) ≤ (e+40*c+12)*x^2 := by
    nlinarith [Nat.mul_le_mul_left c hxy, Nat.mul_le_mul_left e hy, Nat.mul_le_mul_left c hy, hxy]
  have hfin2 : (2:ℝ)^(e + x*12 + c*(38*x+2)) ≤ (2:ℝ)^((e+40*c+12)*x^2) :=
    pow_le_pow_right₀ (by norm_num) hexp2
  exact ⟨hpart1.trans hfin1, (add_le_add hT1 hT2).trans (hsum.trans (hrest.trans hfin2))⟩

private theorem slope_bound (ρ β2 : ℝ) (hρ0 : 0 ≤ ρ) (hρβ : ρ ≤ β2) (hβ2 : 0 ≤ β2)
    (n m x : ℕ) (hn : n ≤ 19*x) (hm : m ≤ 19*x) :
    SKSharp.Scalar.scalarMovingSlopeCap (Real.sqrt ρ) n m ≤
      β2/2*(19*(x:ℝ))^4*(Real.exp β2)^(38*x+2) := by
  unfold SKSharp.Scalar.scalarMovingSlopeCap SKSharp.Scalar.scalarTreeSlopeCap
  rw [Real.sq_sqrt hρ0]
  have hE1 : 1 ≤ Real.exp β2 := Real.one_le_exp hβ2
  have hEρ : Real.exp ρ ≤ Real.exp β2 := Real.exp_le_exp.mpr hρβ
  have hρE0 : 0 ≤ Real.exp ρ := (Real.exp_pos ρ).le
  have hm' : (m:ℝ) ≤ 19*(x:ℝ) := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ 19*(x:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hx0 : (0:ℝ) ≤ 19*(x:ℝ) := by positivity
  have hpow : (Real.exp ρ)^m ≤ (Real.exp β2)^(19*x) :=
    (pow_le_pow_left₀ hρE0 hEρ m).trans (pow_le_pow_right₀ hE1 hm)
  have hA : (m:ℝ)*(Real.exp ρ)^m*Real.exp ρ ≤ (19*(x:ℝ))*(Real.exp β2)^(19*x)*Real.exp β2 :=
    mul_le_mul (mul_le_mul hm' hpow (by positivity) hx0) hEρ hρE0 (by positivity)
  have hsq : (n:ℝ)^2*((m:ℝ)*(Real.exp ρ)^m*Real.exp ρ)^2
      ≤ (19*(x:ℝ))^2*((19*(x:ℝ))*(Real.exp β2)^(19*x)*Real.exp β2)^2 :=
    mul_le_mul (pow_le_pow_left₀ hn0 hn' 2) (pow_le_pow_left₀ (by positivity) hA 2)
      (by positivity) (by positivity)
  have hfin : (19*(x:ℝ))^2*((19*(x:ℝ))*(Real.exp β2)^(19*x)*Real.exp β2)^2
      = (19*(x:ℝ))^4*(Real.exp β2)^(38*x+2) := by ring
  have hρ2 : ρ/2 ≤ β2/2 := by linarith
  calc ρ/2*((n:ℝ)^2*((m:ℝ)*(Real.exp ρ)^m*Real.exp ρ)^2)
      ≤ β2/2*((19*(x:ℝ))^2*((19*(x:ℝ))*(Real.exp β2)^(19*x)*Real.exp β2)^2) :=
        mul_le_mul hρ2 hsq (by positivity) (by linarith)
    _ = β2/2*(19*(x:ℝ))^4*(Real.exp β2)^(38*x+2) := by rw [hfin]; ring

private theorem scalarSpeed_le_sq (D : SKUpper.Trial) (hN : 1 ≤ D.N)
    (hρ : D.ρ ∈ Set.Ioo (0:ℝ) 1) : SKUpper.scalarSpeed D ≤ D.β^2 := by
  unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
  have hN' : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hb : 0 ≤ D.β^2 := sq_nonneg _
  have hC : 0 ≤ D.β^2*(1-D.ρ) := mul_nonneg hb (by linarith [hρ.2])
  have key : D.β^2*(1-D.ρ)*((D.N:ℝ)-1)/(D.N:ℝ) ≤ D.β^2*(1-D.ρ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hC]
  have e1 : D.β^2*D.ρ + D.β^2*(1-D.ρ) = D.β^2 := by ring
  linarith [key, e1]

private theorem rate_le {β : ℝ} (r : SKSharp.Primitive.Row β) : r.Q.scalarRate ≤ β^2 := by
  have hq : r.Q.scalarRate = SKUpper.scalarSpeed r.D :=
    SKSharp.Heat.CompactRow.ofTrial_scalarRate r.D r.hn r.hN r.ht r.hc
  rw [hq]
  have hN1 : 1 ≤ r.D.N := by rw [r.hN]; omega
  have h := scalarSpeed_le_sq r.D hN1 r.ht
  rw [r.beta] at h
  exact h

public theorem PrimitiveScale : SKSharp.Primitive.ScaleStatement := by
  intro β _hβ
  obtain ⟨k, hk⟩ := numeric_bound (β^2) (Real.exp (β^2)) (SKSharp.Cavity.cumulantMoveCap 4)
    (Real.one_le_exp (sq_nonneg β)) (SKSharp.Cavity.cumulantMoveCap_nonneg 4) (sq_nonneg β)
  refine ⟨k, ?_⟩
  intro r o T R hR
  have hmem : R ∈ SKSharp.Heat.Placement.routes 0 T.L T.tree := (List.mem_filter.mp hR).1
  have ha4 : o.a ≤ 4 := (Finset.mem_Icc.mp o.bound).2
  have hcard : (SKSharp.Primitive.marksA o).card = o.a := Finset.card_range _
  have hLlen : T.L.length = 2*o.a := by
    have h := congrArg List.length T.tagsL
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, hcard] at h
    exact h
  have hLle : T.L.length ≤ 8 := by omega
  have hTsize : T.tree.size = 3*o.h+3 := by
    show (SKSharp.jointTree T.y).size = 3*o.h+3
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_size]
    simp [SKSharp.jointPast]
  have hn0 : T.tree.size + 2*T.L.length ≤ 19*(o.h+1) := by omega
  have hRsize : R.tree.size ≤ 19*(o.h+1) := by
    have h := (SKSharp.Heat.Placement.route_size hmem).1
    omega
  have hcB : SKSharp.Heat.Sites.cumulantBound (SKSharp.Primitive.marksA o) ≤ 2^25 := by
    unfold SKSharp.Heat.Sites.cumulantBound
    rw [hcard]
    apply pow_le_pow_right₀ (by norm_num)
    calc (o.a+1)^2 ≤ 5^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 25 := by norm_num
  have hcB0 : 0 ≤ SKSharp.Heat.Sites.cumulantBound (SKSharp.Primitive.marksA o) := by
    unfold SKSharp.Heat.Sites.cumulantBound
    positivity
  have hcM : SKSharp.Cavity.cumulantMoveCap (SKSharp.Primitive.marksA o).card ≤
      SKSharp.Cavity.cumulantMoveCap 4 :=
    SKSharp.Cavity.cumulantMoveCap_mono (by rw [hcard]; omega)
  have hSM := slope_bound r.Q.scalarRate (β^2) r.Q.scalarRate_pos.le (rate_le r) (sq_nonneg β)
    R.tree.size R.tree.size (o.h+1) hRsize hRsize
  have hsx : ((T.tree.size + 2*T.L.length : ℕ):ℝ) ≤ 19*((o.h+1:ℕ):ℝ) := by
    exact_mod_cast hn0
  have hnum := hk (o.h+1) (by omega) ((T.tree.size + 2*T.L.length : ℕ):ℝ) T.L.length
    (SKSharp.Heat.Sites.cumulantBound (SKSharp.Primitive.marksA o))
    (SKSharp.Cavity.cumulantMoveCap (SKSharp.Primitive.marksA o).card)
    (SKSharp.Scalar.scalarMovingSlopeCap (Real.sqrt r.Q.scalarRate) R.tree.size R.tree.size)
    (Nat.cast_nonneg _) hsx hLle hcB0 hcB (SKSharp.Cavity.cumulantMoveCap_nonneg _) hcM
    (SKSharp.Scalar.scalarMovingSlopeCap_nonneg _ _ _) hSM
  unfold SKSharp.Primitive.Scale
  exact ⟨hnum.1, hnum.2⟩

end SKSharp.Short.Proofs
