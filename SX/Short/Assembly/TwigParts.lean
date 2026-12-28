module
public import SX.Short.Statements.Twig
public import SX.Short.Tests.Twig

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open Twig UpperFlank BudgetScale

theorem twigMoments (t : TrimStatement) (h : ThermStatement) (s : ShellStatement)
    (p : PredictorStatement) (c : CubeStatement) : TwigMomentsStatement := by
  intro f
  obtain ⟨C,hC,hT⟩ := h f
  obtain ⟨J,hJ,hS⟩ := s f
  obtain ⟨K,hK,hP⟩ := p f J hJ
  obtain ⟨G,hG,hB⟩ := c f C K hC hK
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [t f,hT,hS,hP,hB] with n ht hh hs hp hc
  intro b hn
  exact ⟨ht b hn,hh b hn,hc b hn (ht b hn) (hh b hn) (hp b hn (ht b hn) (hs b hn))⟩

theorem twigStencils (s : SideLawStatement) (r : NamedStatement) : StencilStatement := by
  intro f b l e τ hτ U hU
  obtain ⟨K,h₁,h₂⟩ := s f b l e τ hτ U hU
  exact ⟨K,h₁,r f b l e τ hτ U hU K h₁ h₂⟩

theorem twigOrdAdd {f : Fixed} {b : Band f} {C J : ℝ}
    (u : OrdScalar b C) (v : OrdPhysical b J) : OrdEnd b (max C J) := by
  intro π ho e
  obtain ⟨il,hl⟩ := u π ho e
  obtain ⟨ip,hp⟩ := v π ho e
  have he : ordA b e = ordL b e - ordE b e := by
    funext z
    exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [he]
  refine ⟨il.sub ip,(listAbs_sub il ip).trans ((add_le_add hl hp).trans ?_)⟩
  have hr := radius_pos b.D.positiveSize
  have hA : 0 < b.A := (by norm_num : (0:ℝ)<16).trans_le b.geometry.1
  have hH : 0 < b.H := by unfold Band.H rankWidth Band.r; positivity
  have hM : 0 < b.M := Energy.clockMass_pos b.D b.ht.1
  rw [mul_add (max C J * b.L^2)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hA.le _)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (div_nonneg hH.le hM.le))

theorem twigOrdParts (mom : TwigMomentsStatement) (st : StencilStatement)
    (inc : IncrementStatement) (pr : PrunedStatement) (bm : BorelStatement)
    (sl : SlopeStatement) (sum : SumControlStatement) (full : FullStatement)
    (disc : DisconnectedStatement) (cl : ClipIdentityStatement) (rep : ReplacementStatement)
    (raw : OrdRawStatement) (scalar : OrdScalarStatement) (phys : OrdPhysicalStatement) :
    OrdEndStatement := by
  intro f
  obtain ⟨C,K,hC,hK,hm⟩ := mom f
  obtain ⟨k,hk⟩ := sl f
  obtain ⟨F,hF,hf⟩ := disc f
  obtain ⟨J,hJ,hj⟩ := rep f
  obtain ⟨U,hU,hu⟩ := scalar f k K hK
  obtain ⟨V,_,hv⟩ := phys f F J C hF hJ hC
  refine ⟨max U V,hU.trans (le_max_left _ _),?_⟩
  filter_upwards [hm,hj,hu,hv] with n m r u v
  intro b hn
  obtain ⟨_,hT,hB⟩ := m b hn
  exact twigOrdAdd (u b hn (bm f b) (sum f b) (hk b) (raw f b (st f b) (pr f b)) hB)
    (v b hn (bm f b) (hf b (full shortTwigScalar f b))
      (r b hn (cl f b (st f b) (inc f b))) hT)

theorem twigEnlarge {f : Fixed} {b : Band f} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : Shift b Z a) {C : ℝ} {i j : ℕ} (sc : Scaled s C i) (un : Unscaled s j) :
    Scaled s C (max i j) ∧ Unscaled s (max i j) := by
  have hK {x y : ℕ} (h : x ≤ y) : s.K x ≤ s.K y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul_right ((s.m+1)^2) h)) (by unfold shortPolynomial; positivity)
  have hM : 0 < b.M := Energy.clockMass_pos b.D b.ht.1
  exact ⟨⟨sc.1,sc.2.1,fun h => (sc.2.2 h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK (le_max_left _ _))
        (by positivity)) (sq_nonneg _))⟩,
    un.1,un.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hK (le_max_right _ _)) (by positivity)) hM.le)⟩

theorem twigShiftParts (mom : TwigMomentsStatement) (st : StencilStatement)
    (inc : IncrementStatement) (pr : PrunedStatement) (bm : BorelStatement)
    (sl : SlopeStatement) (sum : SumControlStatement)
    (ready : ReadyStatement) (word : WordStatement) (raw : RawScaleStatement)
    (scaled : ScaledStatement) (pair : PairPricesStatement) (cost : EnergyCostStatement)
    (res : ResolutionStatement) (ax : AxialStatement) (dr : DriftStatement)
    (rmv : RemoveStatement) (tr : TraceStatement) (re : ResidualStatement)
    (dir : PhysicalStatement) (un : UnscaledStatement) (growth : GrowthReady growthPair) :
    ShiftEndStatement := by
  intro Z _ f a
  obtain ⟨C,K,hC,hK,hm⟩ := mom f
  obtain ⟨k,hk⟩ := sl f
  obtain ⟨w,hw⟩ := word f
  obtain ⟨r,hr⟩ := raw f a w
  obtain ⟨G,i,hG,hs⟩ := scaled f K k r hK
  obtain ⟨c,hp⟩ := pair growth Z f
  obtain ⟨u,hu⟩ := cost c C hC
  obtain ⟨l,hl⟩ := ax
  obtain ⟨d,hd⟩ := dr f w
  obtain ⟨o,ho⟩ := rmv
  obtain ⟨v,hv⟩ := dir a l d o
  obtain ⟨j,hj⟩ := un f C u v hC
  refine ⟨G,max i j,hG,?_⟩
  filter_upwards [hm,hp] with n m p
  intro b hn s
  obtain ⟨ht,hT,hB⟩ := m b hn
  have h := ready f b Z a s
  have hW := hw b Z a s ht (pr f b) h
  have hR := hr b Z s ht (st f b) (pr f b) h hW
  have hE := hu f b Z a s hT h (p b hn a s h)
  have hP := hv f b Z s (st f b) (inc f b) (sum f b) ⟨k,hk b⟩ h
    (hl f b Z a s h) (hd b Z a s h ht (res f b) hW) (ho f b Z a s h)
    (tr f b Z a s h) (re f b Z a s h (res f b))
  exact twigEnlarge s (hs b Z a s hB (hk b) (bm f b) (sum f b) h hR)
    (hj b Z a s (bm f b) hT h hE hP)

end
end SKSharp
