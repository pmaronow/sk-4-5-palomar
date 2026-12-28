module
public import SX.Long.Statements.Transfer
public import SX.Long.Assembly.Path
public import SX.Long.Assembly.Cost
public import SX.Long.Assembly.Spine
public import SX.Long.Assembly.Exterior
public import SX.Long.Assembly.Taylor

@[expose] public section

namespace SKSharp.Long

theorem path_transfers (h : PathLeavesStatement) :
    LongProjectionTransferStatement ∧ LongFreshTransferStatement := by
  obtain ⟨b,p,r,f⟩ := h
  exact ⟨projection_transfer b p r, fresh_transfer b p r f⟩

theorem spine_prices (h : SpineLeavesStatement) :
    ReadoutStatement ∧ MovingStatement ∧ MixedStatement := by
  obtain ⟨s,a,b,c,m,i,o,t,u⟩ := h
  exact ⟨readout_of_spine ⟨s.1,a,b,c⟩, moving_of_spine ⟨s,m,i⟩, mixed_of_spine ⟨s,o,t,u⟩⟩

theorem generation_of_leaves (h : CostLeavesStatement) : GenerationStatement := by
  obtain ⟨s,q,t⟩ := h
  obtain ⟨a,b,c⟩ := spine_prices s
  obtain ⟨f,g⟩ := taylor_of_parts t
  exact generation_of_parts a b (exterior_of_parts q) c f g

theorem cost_transfer (h : CostLeavesStatement) : LongCostTransferStatement :=
  costs_of_generation (generation_of_leaves h)

theorem transfer_of_leaves (h : LongLeavesStatement) : LongTransferStatement := by
  obtain ⟨p,f⟩ := path_transfers h.1
  exact longTransfer_of_parts p f (cost_transfer h.2)

theorem for_consumers (h : LongLeavesStatement) : ConsumerTransferStatement := by
  intro n x v e
  obtain ⟨fresh,prices⟩ := transfer_of_leaves h n x v e
  exact ⟨fresh,long_of_prices prices⟩

end SKSharp.Long
