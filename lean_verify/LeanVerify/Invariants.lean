import LeanVerify.Transitions
namespace LeanVerify
def augurx_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= augurx_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
