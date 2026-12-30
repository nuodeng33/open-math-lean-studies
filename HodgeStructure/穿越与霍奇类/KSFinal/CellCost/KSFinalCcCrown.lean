import KSFinalCcLeaves

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem leaf_flux (k : Key a) : flux k (leaves a)=0 := by
  have h : flux k (leaves a) = ∑ j∈Finset.range (2^a),
      charge k.1.val k.2.val (node false a j) := by
    change ((leaves a).map (charge k.1.val k.2.val)).sum=_
    rw [leaves,Multiset.map_map]
    rfl
  rw [h]
  simp [charge,not_le.mpr k.1.isLt]

theorem crown_flux (k : Key a) : flux k (crown a)=1 := by
  rw [crown,map_add,map_add,read_atom,leaf_flux,read_atom]
  simp [charge,multiplier,Nat.mod_one]

theorem crown_profile (a : ℕ) : profile a (crown a)=fun _ => 1 := by
  funext k
  simp [profile,crown_flux]

theorem number (a : ℕ) : Fintype.card (Key a)+1=2^a := by
  have he := geom_sum_mul_add (1:ℕ) a
  simp only [mul_one] at he
  simpa [Key,Fintype.card_sigma,Fin.sum_univ_eq_sum_range] using he

theorem crown_cost (a : ℕ) : cost a (crown a)+1=2^a := by
  rw [cost_profile,crown_profile,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  exact_mod_cast number a

theorem every_gate (ha : 0<a) :
    allSigns a (crown a) ∧ Run a (crown a) (fun _ => 1) 0 ∧
      ∀ p q, Run a (crown a) p q → ∀ k, p k=q k+1 := by
  have h := crown_makes ha
  refine ⟨made_signs h,?_,?_⟩
  · have hh := canonical (crown_live a) h
    have hp : positive a (crown a)=fun _ => 1 := by
      funext k
      simp [positive,crown_flux]
    have hn : negative a (crown a)=0 := by
      funext k
      simp [negative,crown_flux]
    rwa [hp,hn] at hh
  intro p q hr k
  have he := hr.plan.balance k
  rw [crown_flux] at he
  omega

end CellCost
end
end KSFinal
