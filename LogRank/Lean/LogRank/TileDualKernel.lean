module

public import LogRank.TileHalfBase
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Logic.Equiv.Fintype

/-! Choose an integer basis with a prescribed number of final coordinates
in the kernel of an integer linear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

private theorem tail_equiv (h : k ≤ n) (e : Fin (n-k) ↪ Fin n) :
    ∃ g : (Fin k ⊕ Fin (n-k)) ≃ Fin n, ∀ i, g (.inr i) = e i := by
  let f : (Fin k ⊕ Fin (n-k)) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun i => f (.inr i)) e
    (fun _ _ hx => Sum.inr.inj (f.injective hx)) e.injective
  exact ⟨f.trans p,hp⟩

theorem kernel_tail {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (A : M →ₗ[R] (Fin k → R)) (hk : k ≤ n) :
    ∃ (c : Basis (Fin n) R M) (g : (Fin k ⊕ Fin (n-k)) ≃ Fin n),
      ∀ j, A (c (g (.inr j))) = 0 := by
  let _ : Module.Finite R M := Module.Finite.of_basis b
  obtain ⟨m,s⟩ := (LinearMap.ker A).smithNormalForm b
  have hn := (LinearMap.ker A).finrank_quotient_add_finrank
  rw [A.quotKerEquivRange.finrank_eq,finrank_eq_card_basis s.bN,finrank_eq_card_basis b,
    Fintype.card_fin,Fintype.card_fin] at hn
  have hr := (LinearMap.range A).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hr
  have hh : n-k ≤ m := by omega
  have hz (i : Fin m) : A (s.bM (s.f i)) = 0 := by
    have hne : s.a i ≠ 0 := by
      intro hv
      apply s.bN.ne_zero i
      exact Subtype.ext (by rw [s.snf,hv,zero_smul]; rfl)
    have hv : A (s.bN i) = 0 := (s.bN i).property
    rw [s.snf,map_smul] at hv
    exact (smul_eq_zero.mp hv).resolve_left hne
  obtain ⟨g,hg⟩ := tail_equiv hk ((Fin.castLEEmb hh).trans s.f)
  refine ⟨s.bM,g,fun j => ?_⟩
  rw [hg]
  exact hz (Fin.castLE hh j)

end LogRank.Tile
