module

public import StructureCompetition.PrefixFamilies.Parameters

/-! PREFIX-CONTACT. The six specified generators give the whole space, including the cubic condition. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable (θ : Parameters) {p q : ℝ[X]}

def pair := augment first (A θ)
def triple := augment (pair θ) (B θ)
def fourth := augment (triple θ) (S θ)

lemma first_le_space : first ≤ space θ :=
  fun p hp => small_mem θ (program_degree program_first p hp)

lemma A_pair : A θ ∈ pair θ := new_mem _ _
lemma B_triple : B θ ∈ triple θ := new_mem _ _
lemma S_fourth : S θ ∈ fourth θ := new_mem _ _

lemma fourth_le : fourth θ ≤ space θ :=
  augment_le (augment_le (augment_le (first_le_space θ) (A_mem θ)) (B_mem θ)) (S_mem θ)

lemma expansion (hp : p ∈ space θ) :
    p = C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2+
      C (p.coeff 4)*A θ + C (p.coeff 5)*B θ + C (p.coeff 6)*S θ := by
  obtain ⟨hd,eq⟩ := (mem_space _).mp hp
  have h : p.coeff 3 = θ.u*p.coeff 4 + θ.v*p.coeff 5 + θ.w*p.coeff 6 := by
    change p.coeff 3 - θ.u*p.coeff 4 - θ.v*p.coeff 5 - θ.w*p.coeff 6 = 0 at eq
    linarith
  ext i
  by_cases hi : i ≤ 6
  · interval_cases i <;> norm_num [A,B,S,coeff_X_pow,h]; ring
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
  simp [A,B,S,coeff_X_pow,coeff_C,coeff_X,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
    show i ≠ 5 by omega,show i ≠ 6 by omega]

theorem full_space : fourth θ = space θ := by
  apply le_antisymm (fourth_le θ)
  intro p hp
  rw [expansion θ hp]
  have le : first ≤ fourth θ := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h₀ : C (p.coeff 0) ∈ first := by
    simpa using mul_C_mem (p.coeff 0) (V := first) (old_mem initial_one)
  apply (fourth θ).add_mem _ (mul_C_mem _ (S_fourth θ))
  apply (fourth θ).add_mem _ (mul_C_mem _ (old_mem (B_triple θ)))
  apply (fourth θ).add_mem _ (mul_C_mem _ (old_mem (old_mem (A_pair θ))))
  exact le (first.add_mem (first.add_mem h₀ (mul_C_mem _ (old_mem initial_X)))
    (mul_C_mem _ (new_mem _ _)))

end
end StructureCompetition.PrefixFamilies
