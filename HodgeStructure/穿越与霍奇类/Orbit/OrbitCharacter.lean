import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import OrbitScore

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]

open scoped Classical

variable [AddCommGroup G]
abbrev Tests (G : Type) [AddCommGroup G] := {ψ : AddChar G ℂ // ψ ≠ 0}
def orbit (a : I → AddChar G ℂ) (g : G) : V I := WithLp.toLp 2 fun i => a i g

def Covers (a : I → AddChar G ℂ) : Prop :=
  ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ∃ i j, a i - a j = ψ

theorem tests_card : Fintype.card (Tests G) = Fintype.card G - 1 := by
  exact (Fintype.card_subtype_compl (fun ψ : AddChar G ℂ => ψ = 0)).trans
    (by rw [AddChar.card_eq, Fintype.card_subtype_eq])

theorem tests_ne [Nontrivial G] : Nonempty (Tests G) := by
  apply Fintype.card_pos_iff.mp
  rw [tests_card]
  exact Nat.sub_pos_of_lt Fintype.one_lt_card

theorem test_sum {g : G} (h : g ≠ 0) :
    (∑ φ : Tests G, φ.val g) = -1 := by
  rw [← Finset.sum_subtype (Finset.univ.erase (0 : AddChar G ℂ))
    (p := fun φ => φ ≠ 0) (by simp) (fun φ => φ g)]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
    AddChar.sum_apply_eq_zero_iff_ne_zero.mpr h]
  simp

variable (a : I → AddChar G ℂ)

theorem char_unit (g : G) (i : I) : ‖orbit a g i‖ = 1 := (a i).norm_apply g

theorem char_ortho (ha : Function.Injective a) : Ortho (orbit a) := by
  intro i j
  calc
    _ = ∑ g, (a j - a i) g := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, mul_comm]
      rfl
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      simp only [sub_eq_zero, ha.eq_iff, eq_comm]

theorem char_pairs (hc : Covers a) :
    ∃ b c : Tests G → I, (∀ j, b j ≠ c j) ∧ MixSum (orbit a) b c := by
  choose b c he using fun ψ : Tests G => hc ψ.val ψ.property
  refine ⟨b,c,fun j h => j.property ?_,?_⟩
  · rw [← he j, h, sub_self]
  intro g h hne
  rw [← test_sum (sub_ne_zero.mpr hne.symm)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he j, AddChar.sub_apply, AddChar.map_neg_eq_conj]
  simp only [orbit,WithLp.ofLp_toLp, sub_eq_add_neg,AddChar.map_add_eq_mul,
             AddChar.map_neg_eq_conj]

variable [Nonempty I] [Nontrivial G]

theorem char_full (ha : Function.Injective a) {j : ℕ} (hj : Fintype.card G ≤ j) :
    cost (orbit a) (Tests G) j = gap I := by
  have := tests_ne (G := G)
  exact cost_full _ (char_unit a) (char_ortho a ha) hj

theorem char_short (hc : Covers a) {j : ℕ} (hj : 1 ≤ j) (hm : j < Fintype.card G) :
    gap I < missGap I (Tests G) ∧ missGap I (Tests G) ≤ cost (orbit a) (Tests G) j := by
  have := tests_ne (G := G)
  obtain ⟨b,c,hbc,hs⟩ := char_pairs a hc
  exact ⟨gap_lt,cost_missing _ (char_unit a) hbc hs hj hm⟩

end OrbitBudget
