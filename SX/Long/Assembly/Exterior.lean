module
public import SX.Long.Statements.Exterior
public import SX.Long.Assembly.ExteriorMotion
public import SX.Long.Assembly.ExteriorTwig
public import SX.Long.Assembly.ExteriorData

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long
noncomputable section
namespace Exterior
open UpperFlank

theorem partition_of_stamps (s : StampsStatement) (loc : LocateTwigStatement) :
    PartitionStatement := by
  intro d f z hz
  rw [s d f z hz]
  congr 1
  exact Finset.sum_congr rfl fun u _ =>
    loc d.D d.ht.1 d.geo.clock d.geo.mass d.m d.Q d.H f.i f.j f.ne u z.1 z.2
      hz.1 hz.2.1 hz.2.2

theorem price_of_parts (ex : ExpandStatement) (tr : TraceTwigStatement)
    (p : PanelsStatement) (s : PartitionStatement) (c : ExtendStatement)
    (l : LimitStatement) (r : ChartStatement) (a : PoolEstimateStatement)
    (m : MotionStatement) (w : TwigStatement) : PriceStatement := by
  intro d t h
  obtain ⟨book,hs⟩ := p
  choose G hG using fun I => c d (book I)
  have hp (I : Selected) : Paid d.π (diff (G I)) (t^6*cost d) :=
    l d t h (book I) (G I) (hG I) (fun y hy R hr => m d t h ⟨book I,R,hr,y,hy⟩)
  obtain ⟨hi,ha⟩ := a d t h book hs G hp fun I u => w d t h (book I) u
  have he : d.quadratic =ᵐ[d.π] diff (weighted d book G) :=
    r ex tr s d h.support book hs G hG
  exact ⟨hi.congr he.symm, (integral_congr_ae (he.mono fun _ he' => congrArg abs he')).trans_le ha⟩

theorem price_of_group (ex : ExpandStatement) (m : MotionStatement)
    (w : TwigPartsStatement) (h : TracePartsStatement) : PriceStatement := by
  obtain ⟨loc,p,s,c,l,r,a⟩ := h
  exact price_of_parts ex w.1 p (partition_of_stamps s loc) c l r a m (twig_of_group w)

theorem uniform_price (dd : DataStatement) (price : PriceStatement) :
    Across fun d t => Paid d.π d.quadratic (t*d.quadScale) := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,hk,h⟩ := dd β hβ K R hR
  refine ⟨C^9,k*9,one_le_pow₀ hC,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro d hd he hr hs t ht
  let b := C * logSize n^k
  have hL : 0 ≤ logSize n := zero_le_one.trans (upperLogSize_ge_one n)
  have hbase : b^9 ≤ t := by
    unfold b
    rw [mul_pow,← Real.rpow_natCast (logSize n^k),← Real.rpow_mul hL]
    norm_num
    exact ht
  have hD := hn d hd he hr hs b le_rfl
  obtain ⟨hi,hp⟩ := price d b hD
  have hA : 0 ≤ d.A := div_nonneg d.ht.1.le (sq_nonneg _)
  have hq : 0 ≤ d.quadScale := by
    exact mul_nonneg (by unfold pressureBudget; positivity) (Real.rpow_nonneg hA _)
  refine ⟨hi,hp.trans ?_⟩
  calc
    _ ≤ b^8 * (b*d.quadScale) := mul_le_mul_of_nonneg_left hD.scale.rate.2 (by positivity)
    _ = b^9*d.quadScale := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase hq

end Exterior

theorem exterior_of_parts (h : ExteriorPartsStatement) : ExteriorStatement := by
  intro _ ex _ _ _ _
  obtain ⟨d,m,w,t⟩ := h
  exact Exterior.uniform_price (Exterior.data_of_group d)
    (Exterior.price_of_group ex (Exterior.motion_of_group m) w t)

end
end SKSharp.Long
