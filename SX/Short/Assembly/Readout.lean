module
public import SX.Short.Statements.Readout

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortFrame : ShortFrameStatement := by
  intro trace h s n x
  have size : 2 ≤ x.D.N := x.time.1.symm ▸ x.size
  let m := x.D.N-1
  have hm : 0 < m := by unfold m; omega
  have hN : x.D.N = m+1 := by unfold m; omega
  have ht : x.D.ρ ∈ Ioo (0:ℝ) 1 :=
    ⟨x.penalty.1,x.time.2.2.1.trans_lt (x.ht.trans_lt (by norm_num))⟩
  have hc := WeakClock.of_upper x.geometry.2.1
  obtain ⟨T,hT⟩ := trace h.norm h.exp h.move x.D m hm hN ht hc x.geometry.2.2.1
  exact ⟨m,hm,hN,ht,hc,T,hT⟩

theorem shortSeedFamily (mean : ShortMeanListStatement) (surv : ShortSurvivorStatement)
    (pair : ShortPairListsStatement) (changeSeed : ShortSeedChangeStatement)
    (initial : ShortInitialStatement) (all : ShortCompleteStatement)
    (single : ShortSingleSeedStatement) (diff : ShortDifferenceSeedStatement) :
    ShortSeedFamilyStatement := by
  intro h s
  filter_upwards [all h Level s,all h (Level × Level) s] with k hm hp
  filter_upwards [hm,hp] with n m p
  intro x hx f
  obtain ⟨i,j⟩ := initial x f
  constructor
  · intro ζ a b hc
    have val := mean x ζ a b hc
    have price := single _ val f k (m x hx _ val f)
    unfold ShortRun.Seed at price
    rw [i] at price
    exact price
  · intro π hπ
    have hv := pair x (surv x) π hπ
    have v₀ := hv false false id
    have v₁ := hv true false (fun _ => rfl)
    have v₂ := hv true true id
    have a := single _ v₀ f k (p x hx _ v₀ f)
    have b := diff _ _ v₁ v₂ rfl rfl rfl rfl rfl rfl f k (p x hx _ v₁ f) (p x hx _ v₂ f)
    unfold ShortRun.Seed at a b
    rw [(j π hπ).1] at a
    exact ⟨a,changeSeed _ x.D x.η (pairRank x.η) (x.χ π) _ _ x.r x.A (x.H*x.W) x.H
      (4*k) 0 k x.d (j π hπ).2 b⟩

theorem shortReadout (useP : ShortPrimitiveUseStatement) (primitive : ShortPrimitiveProbeStatement)
    (seed : ShortSeedFamilyStatement) (mean : ShortMeanPricesStatement)
    (usePair : ShortPairUseStatement) (pair : ShortTiePairStatement)
    (ordered : ShortOrderedRemainderStatement) (exterior : ShortTieExteriorStatement)
    (twig : ShortTwigOrderedStatement) : ShortReadoutStatement := by
  intro h s
  have pay := ordered h.norm h.exp h.move h.err exterior twig s
  filter_upwards [useP primitive s,seed h s,mean h s,pay] with k p a b c
  filter_upwards [p,a,b,c] with n hp ha hb hc
  intro x hx f
  obtain ⟨P,hP,idP⟩ := hp x hx f
  obtain ⟨left,right⟩ := ha x hx f
  constructor
  · refine ⟨P,hP,?_⟩
    intro ζ j t hcap
    exact ⟨_,_,_,_,_,left ζ j t hcap,hb x hx f P idP ζ j t hcap⟩
  · intro π hπ
    obtain ⟨a₁,a₂⟩ := right π hπ
    have read := (usePair h pair x f π hπ).2.2.2
    have rem := (hc x hx f.m f.hm f.size f.ht f.hc f.T f.ready π hπ).2
    exact ⟨_,_,a₁,a₂,read.trans (add_le_add le_rfl rem)⟩

theorem shortProofPlan : ShortProofPlanStatement := by
  intro growth strip dir readout trace norm exp move err s
  have h : ShortInputs := ⟨norm,exp,move,err,growth,strip,dir⟩
  obtain ⟨k,hk,hn⟩ := ((eventually_ge_atTop 16).and (readout h s)).exists
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 1 ≤ shortMeanC k := by
    have hc : 0 ≤ shortSeedConstant (4*k) k := by unfold shortSeedConstant; positivity
    unfold shortMeanC
    linarith only [hk',hc]
  refine ⟨k,shortMeanC k,200,k,4*k,k,k,hk',hm,by norm_num,by positivity,by positivity,?_⟩
  filter_upwards [hn] with n hn'
  intro x hx
  obtain ⟨f⟩ := shortFrame trace h x
  exact hn' x hx f

end
end SKSharp
