import PolarDecode

namespace Polar

theorem certificate :
    support=true ∧ boundary=true ∧ Indep Q4 15 ∧
    (baseRows.length=24 ∧ (baseRows.all fun r => inner r Q % 31 == 0)=true) ∧
    Indep baseRows 24 ∧ Residue.linearChecks=true ∧ Residue.opens=true ∧
    Indep Residue.atFive 21 ∧
    ∀ x y z q t, (x,y,z,q,t) ∈ Residue.jobs →
      ∀ i, coeff (Residue.combine (Residue.conv x y) (Residue.conv Residue.P q)) i % 31 =
                coeff z i := by
  exact ⟨values,at_infinity,quartic_rank,incidence,contact_rank,Residue.linear_ok,
    Residue.regular,Residue.distinct,Residue.all_relations⟩

end Polar
