import LeanVerify.Invariants
namespace LeanVerify
theorem augurx_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : augurx_gateMint st amt val = none := by
  simp [augurx_gateMint, hLock]

theorem augurx_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * augurx_gateUnitCostWei) : augurx_gateMint st amt val = none := by
  unfold augurx_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem augurx_gate_zero_owner_rejected (st : ContractState) :
    augurx_gateAcceptOwner st 0 = none := by
  simp [augurx_gateAcceptOwner]
end LeanVerify
