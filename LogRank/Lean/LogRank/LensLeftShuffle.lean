module

public import LogRank.Lens

/-! Average over row permutations first to use just one orthogonality identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Finset Equiv Matrix Match
variable {g : ℕ} {H L : Type}

def rows (F : Tensor H L g) : Tensor H L g :=
  fun z => shuffle (fun x => F (x,z.2)) z.1

theorem rows_sym (F : Tensor H L g) : rows (sym F) = sym F := by
  funext ⟨x,y⟩
  apply congrFun (shuffle_invariant (fun a => sym F (a,y)) ?_)
  intro a σ
  simpa only [Perm.coe_one, Function.comp_id] using sym_perm F a y σ 1

variable [Fintype H] [Fintype L]

theorem rows_pair (F G : Tensor H L g) :
    rows F ⬝ᵥ G = F ⬝ᵥ rows G := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun y _ => shuffle_pair (fun x => F (x,y)) (fun x => G (x,y))

theorem rows_mass (F : Tensor H L g) :
    mass (rows F) = F ⬝ᵥ rows F := by
  rw [mass, rows_pair]
  congr 1
  funext ⟨x,y⟩
  exact congrFun (shuffle_invariant (shuffle (fun a => F (a,y)))
    (fun a σ => shuffle_perm _ a σ)) x

theorem sym_mass_le (F : Tensor H L g) :
    mass (sym F) ≤ mass (rows F) := by
  have he : rows F ⬝ᵥ sym F = mass (sym F) := by
    rw [rows_pair, rows_sym, mass_sym]
  have h := mass_nonneg (rows F - sym F)
  rw [mass,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm (sym F) (rows F),he] at h
  unfold mass at *
  linarith

theorem rows_mass_reindex (F : Tensor H L g) (σ : Perm (Fin g)) :
    mass (rows (fun z => F (z.1 ∘ σ,z.2 ∘ σ))) = mass (rows F) := by
  rw [mass, mass, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl L)) _ _ ?_
  intro y
  have he : (σ.symm.arrowCongr (Equiv.refl L)) y = y ∘ σ := by ext; simp
  simp only [he, rows, shuffle_input (fun a => F (a,y ∘ σ)) σ]

end LogRank.Lens.Left
