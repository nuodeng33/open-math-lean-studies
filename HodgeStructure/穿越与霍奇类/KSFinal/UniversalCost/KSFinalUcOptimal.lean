import KSFinalUcPattern

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

theorem obstruction {k a : ℕ} (hk : 3≤k) (ha : Universal k a) : k≤a := by
  by_contra! h
  let F : Fin k→Fin k→Prop := fun j i => j≠i
  have hx : ∀ i,∃ j,F j i := by
    intro i
    by_cases he : i.val=0
    · exact ⟨⟨1,by omega⟩,fun hn => by
        have hh := congrArg Fin.val hn
        change 1=i.val at hh
        omega⟩
    exact ⟨⟨0,by omega⟩,fun hn => he (congrArg Fin.val hn.symm)⟩
  obtain ⟨S,n,hb,he⟩ := ha k F hx
  have hf : Best a (∑ i,S i) (∑ i,n i) := by
    apply (additivity (I:=Finset.univ) (fun i _ => hb i)).mpr
    intro J _ hc
    have hj : ∃ j,j∉J := by
      by_contra! hh
      rw [Finset.eq_univ_of_forall hh,Finset.card_univ,Fintype.card_fin] at hc
      omega
    obtain ⟨j,hj⟩ := hj
    apply (all_prices (I:=J) (fun i _ => hb i)).mp
    exact (he J).mpr ⟨j,fun i hi e => hj (e.symm ▸ hi)⟩
  obtain ⟨j,hj⟩ := (he Finset.univ).mp ((all_prices (I:=Finset.univ)
    (fun i _ => hb i)).mpr hf)
  exact hj j (Finset.mem_univ _) rfl

theorem least_levels (r : ℕ) : IsLeast {a | Universal (r+3) a} (r+3) :=
  ⟨universal (r+1),fun _ ha => obstruction (by omega) ha⟩

/-- Conductors are measured in the dyadic scale M=2^(a+2).
    The lower bound allows arbitrary target lengths and costs. -/
theorem least_degree (r : ℕ) :
    IsLeast {m : ℕ | ∃ a, Universal (r+3) a ∧ m=2^(a+2)} (2^(r+5)) := by
  refine ⟨⟨r+3,universal (r+1),rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  have hh := obstruction (show 3≤r+3 by omega) ha
  exact Nat.pow_le_pow_right (by decide) (by omega)

end UniversalCost
end
end KSFinal
