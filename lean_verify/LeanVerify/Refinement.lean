import LeanVerify.Correctness
namespace LeanVerify
def augurx_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (augurx_gateMint augurx_gateInit 2 (2 * augurx_gateUnitCostWei)).isSome = true := by decide
example : augurx_gateMint { augurx_gateInit with locked := 2 } 1 augurx_gateUnitCostWei = none := by decide
example : augurx_gateAcceptOwner augurx_gateInit 0 = none := by decide
end LeanVerify
