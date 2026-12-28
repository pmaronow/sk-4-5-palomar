module
public import SX.EarlyLong.Statements.Geometry

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank BudgetScale

theorem prepare_of_parts (hD : DefectScaleStatement) (hS : RowScalesStatement)
    (hO : OriginalStatement) : PrepareStatement := by
  intro β hβ K
  obtain ⟨C,hC,coarse⟩ := middleCoarseDefect hβ
  obtain ⟨W,K₀,B,_,_,hW,hK,hB,_,_,mom⟩ := trialCenterMoments hβ
  obtain ⟨R,hR,scale⟩ := hD β hβ C W K₀ B hC hW hK hB
  refine ⟨R,hR,?_⟩
  filter_upwards [coarse,mom] with n hn hf
  intro x he
  subst n
  have hd := hn x.O.ρ x.start (x.stop.trans_lt (by norm_num)) x.O x.node x.ord x.μ x.pen
  obtain ⟨hc,hs,_⟩ := hf x.O.ρ x.start x.stop x.O x.node x.ord x.μ x.pen
  obtain ⟨comp,sq,small,defect_le,cover,compare⟩ := scale K x hd hc hs
  obtain ⟨dom,band,mass⟩ := hO β K x
  obtain ⟨stable,widths⟩ := hS β K x
  let y : Band β R K.far :=
    ⟨x.site,x.node.2.1,x.i,x.original,W*pressureWidth x.D,x.node.2.2.2,comp,sq,small,
      defect_le,x.start,x.span,x.high,x.last,dom,mass,⟨x.Cv,x.cv_pos,x.regular⟩⟩
  exact ⟨⟨y,rfl,rfl,rfl⟩,stable,widths,compare,cover,band⟩

theorem supply_of_fresh (fresh : LongFreshStatement) : SupplyStatement := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,h⟩ := fresh β hβ K R hR
  refine ⟨C,k,hC,?_⟩
  filter_upwards [h] with n hn
  intro x he d hL
  have src : LongSource K x.D x.node.2.1 x.i x.survivor x.keep (3*x.C) x.W :=
    Or.inl ⟨x.O,x.μ,x.top,x.C,x.U,rfl,x.ord,x.pen,x.span,rfl,rfl,rfl,rfl⟩
  exact hn x.D he x.node.2.1 x.i ⟨_,_,_,_,src⟩ x.start d.stable x.stop x.node.2.2.2
    x.site.clock x.site.transport hL x.high x.last d.comparison.1 d.comparison.2

theorem survivor_of_parts (tail : TailStatement) (cut : CutoffStatement) :
    SurvivorStatement := by
  intro β hβ K C k hC hk
  obtain ⟨T,hT,ht⟩ := tail β hβ K
  obtain ⟨_,_,mask⟩ := early_actual_near_mask hβ K hC hk
  filter_upwards [ht,mask] with n tn mn
  intro x he hb hdom mean
  obtain ⟨P,hP⟩ := mean
  obtain ⟨hL,hkL⟩ := cut x.site k x.A hk hb
  have hh := (tn x he hL hdom).2
  subst n
  obtain ⟨hmeas,hpoint,_⟩ := mn x.O.ρ x.start x.stop x.O x.node x.ord x.μ x.pen
    x.span x.i x.high x.last x.original false P T hT hP (fun _ => hkL) hh
  exact ⟨hmeas.inter (measurableSet_le measurable_subtype_coe measurable_const),
    fun q hq => ⟨⟨⟨hq.1.1.1.1,hq.1.2⟩,hq.1.1.1.2⟩,hpoint q hq.1⟩⟩

theorem geometry_test_of_parts (prep : PrepareStatement) (cut : CutoffStatement)
    (surv : SurvivorStatement) (gen : GenerationStatement) : GeometryTestStatement := by
  intro β hβ K
  obtain ⟨R,hR,hp⟩ := prep β hβ K
  refine ⟨R,hR,?_⟩
  intro C k hC hk
  filter_upwards [hp,surv β hβ K C k hC hk] with n pn sn
  intro x he hb
  subst n
  have d := pn x rfl
  exact ⟨d.band,fun P hP => gen β K x R d (cut x.site k _ hk hb).1
    (sn x rfl hb d.dom ⟨P,hP⟩)⟩

theorem ready_of_parts (prep : PrepareStatement) (supply : SupplyStatement)
    (mean : MeanStatement) (cut : CutoffStatement) (surv : SurvivorStatement)
    (gen : GenerationStatement) : ReadyStatement := by
  intro β hβ K
  obtain ⟨R,hR,hp⟩ := prep β hβ K
  obtain ⟨c,d,hc,hf⟩ := supply β hβ K R hR
  obtain ⟨C,k,hC,hk,hm⟩ := mean β hβ R K.far c d hR K.positive.2.2.1 hc
  refine ⟨C,k,R,hC,hk,hR,?_⟩
  filter_upwards [hp,hf,hm,surv β hβ K C k hC hk] with n pn fnn mn sn
  intro x he hb
  have data := pn x he
  have hL := (cut x.site k _ hk hb).1
  have hf' := fnn x he data hL
  obtain ⟨y,hy,hyη,hyi⟩ := data.band
  have my := mn y (by rw [hy]; exact he)
  rw [hy,hyη,hyi] at my
  have m : x.Mean C k := my hf'
  exact ⟨m,gen β K x R data hL (sn x he hb data.dom m)⟩

theorem preparation_of_ready (h : ReadyStatement) : EarlyLongPreparationStatement := by
  intro β hβ K top C Cw Q Cv _ hC _ _ hCv
  obtain ⟨Cm,km,R,hCm,hkm,hR,hReady⟩ := h β hβ K
  refine ⟨2000*(km+1),Cm,km,R,hCm,hkm,hR,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hReady] with n hn ready
  intro ρ hρ hstop O hO ho μ hp D A H Δ _ _ hL hSpan i hi hv hNear U K₀ _
  have hN := hO.1
  have ht := hO.2.2.1
  subst n
  subst ρ
  let x : Row K :=
    ⟨O,μ,hn,hO,hρ,hstop,ho,hp,top,C,Cv,i,U,hC,hCv,hSpan,hi,hv,hNear⟩
  exact ready x rfl hL

theorem preparation_of_parts (hD : DefectScaleStatement) (hS : RowScalesStatement)
    (hO : OriginalStatement) (tail : TailStatement) (cut : CutoffStatement)
    (gen : GenerationStatement) (fresh : LongFreshStatement) (mean : MeanStatement) :
    EarlyLongPreparationStatement :=
  preparation_of_ready (ready_of_parts (prepare_of_parts hD hS hO) (supply_of_fresh fresh)
    mean cut (survivor_of_parts tail cut) gen)

end
end SKSharp.EL
