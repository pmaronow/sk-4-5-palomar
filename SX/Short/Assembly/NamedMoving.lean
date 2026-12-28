module
public import SX.Short.Assembly.MovingDistinct
public import SX.Short.Assembly.Moving
public import SX.Short.Statements.NamedPackage

@[expose] public section
namespace SKSharp
open MovingPlacement Motion

theorem moving_named_grid (hp : MovingNamedPayoffStatement) : MovingUniform gridAgreement := by
  intro s
  filter_upwards [hp s] with k hk
  filter_upwards [hk] with n hn
  exact fun x f h d => namedPrice_grid d (hn x f h d)

theorem moving_named_exterior_of_parts (p : MovingUniform movingPinData)
    (single : MovingSingleStatement) (supp : MovingSupportStatement)
    (cover : MovingCoverStatement) (anchor : MovingAnchorStatement)
    (tr : MovingTransferStatement) (fx : MovingFixedStatement)
    (del : MovingDeleteStatement) (cancel : MovingCancelStatement)
    (pay : MovingNamedPayoffStatement) (bal : MovingNamedBalanceStatement)
    (cells : MovingNamedSlicesStatement) (total : MovingNamedExteriorStatement) :
    MovingUniform movingExteriorPrice := by
  have charts := moving_after (moving_after supp (cover single)) anchor
  have diff := moving_after (moving_both pay (moving_after del cancel)) bal
  have inputs := moving_both (moving_both tr fx) (moving_both p (moving_both charts pay))
  have paid := moving_after inputs cells
  exact moving_after (moving_both (moving_both diff (moving_named_grid pay)) paid) total

namespace ShortNamedMovingLeaves

theorem smooth (d : ShortNamedMovingLeaves) : MovingSmoothStatement := by
  intro ex er
  have pin := d.d03 d.d01 d.d02
  have exterior := moving_named_exterior_of_parts pin d.d12 d.d13 d.d14 d.d15
    d.d16 d.d17 d.d18 d.d19 d.d36 d.d37 d.d38 d.d39
  have col := d.d04 ex.2.2.1 er.2.2.1
  have both := moving_both pin col
  have split := moving_after (moving_both col d.d05) d.d06
  have kernel := moving_after both (d.d08 d.d07)
  have twig := moving_after both d.d09
  have strict := moving_after
    (moving_both (moving_both split kernel) (moving_both twig exterior)) d.d10
  exact d.d11 ex.2.2.1 ex.2.2.2.2 strict

theorem all (d : ShortNamedMovingLeaves) (r : ShortRowLeaves) : ShortMovingStatement := by
  intro h
  have chart := motion_charts r.r01 r.r02
  have geom := motion_after chart d.d24
  have rawData := motion_after chart (d.d25 h.exp h.err h.growth)
  have bound := motion_after (motion_both chart rawData) (d.d26 h.exp)
  have base : ShortAlong core := motion_both chart (motion_both geom rawData)
  have smoothData := d.smooth h.exp h.err
  have column := d.d04 h.exp.2.2.1 h.err.2.2.1
  have reg := motion_after base (d.d28 h.exp column smoothData)
  have price := motion_after base (d.d29 d.d01 smoothData)
  have pairs := motion_both chart geom
  have occ := motion_after pairs d.d27
  have repl := motion_after (motion_both (motion_both base bound) occ) (d.d30 column)
  have tri := motion_both geom (motion_after (motion_both pairs bound) d.d31)
  have receipts := motion_paid (motion_after tri d.d32) (motion_after tri d.d33)
  have frac := motion_after (motion_both (motion_both reg price) (motion_both repl receipts)) d.d34
  exact motion_after (motion_both reg frac) d.d35

end ShortNamedMovingLeaves
end SKSharp
