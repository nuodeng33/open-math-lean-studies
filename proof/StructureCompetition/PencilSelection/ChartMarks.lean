module

public import StructureCompetition.PencilSelection.ChartPrefix
public import StructureCompetition.PencilSelection.Position

/-!
# The two shapes of a direct high product in a standard pencil

PAIR-OBSTRUCTION.md §5. Each direct high product gives either
a mark at a finite position or the degree-twenty direction itself.
The latter has a monic twelve and an operand of degree eight.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def LowMark (P : Prefix) (G : ℝ[X]) : Prop :=
  ∃ p ∈ P.V, ∃ q ∈ P.V, monicTwelve p ∧ q.natDegree = 8 ∧ G-p*q ∈ P.V

variable {P : Prefix} {F G p q v : ℝ[X]} {i j : ℕ}

theorem monicAt_row (hd : p.natDegree = i) (hi : 0 < i) :
    (monicAt i p).Monic ∧ (monicAt i p).natDegree = i := by
  apply monicAt_degree _ hd.le
  have hn : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  rw [← hd,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

theorem monicAt_split (hp : p.natDegree = i) (hq : q.natDegree = j) :
    monicAt (i+j) (p*q) = monicAt i p * monicAt j q := by
  rw [monicAt,monicAt,monicAt,coeff_mul_add_eq_of_natDegree_le hp.le hq.le,
    mul_inv, map_mul]
  ring

theorem high_product_mark (hp : p ∈ P.V) (hq : q ∈ P.V)
    (hd : (p*q).natDegree = 24) :
    Genuine P (monicAt 24 (p*q)) := by
  have ha := product_natDegree (p := p) (q := q) (by omega)
  have hb := bounded_V P _ hp
  have hc := bounded_V P _ hq
  have h₁ : p.natDegree = 12 := by omega
  have h₂ : q.natDegree = 12 := by omega
  exact ⟨monicAt 12 p,mul_C_mem _ hp,monicAt 12 q,mul_C_mem _ hq,
    monicAt_row h₁ (by decide),monicAt_row h₂ (by decide),(monicAt_split h₁ h₂).symm⟩

theorem leading_steps (hp : p ∈ P.V) : p.natDegree ≤ 8 ∨ p.natDegree = 12 := by
  rcases high_augment (bounded_U P) (show 8 < P.T.natDegree by rw [degree_T];decide)
    hp with h|h
  · exact Or.inl (bounded_U P _ h)
  exact Or.inr (h.trans (degree_T P))

theorem low_product_mark (hp : p ∈ P.V) (hq : q ∈ P.V)
    (hd : (p*q).natDegree = 20) (he : G-monicAt 20 (p*q) ∈ P.V) :
    LowMark P G := by
  have ha := product_natDegree (p := p) (q := q) (by omega)
  have hb := leading_steps hp
  have hc := leading_steps hq
  rcases (show DegreeSplit p.natDegree q.natDegree 12 8 by unfold DegreeSplit;omega) with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨monicAt 12 p,mul_C_mem _ hp,monicAt 8 q,mul_C_mem _ hq,
      monicAt_row h₁ (by decide),(monicAt_row h₂ (by decide)).2,by
        rw [← monicAt_split h₁ h₂]; exact he⟩
  exact ⟨monicAt 12 q,mul_C_mem _ hq,monicAt 8 p,mul_C_mem _ hp,
    monicAt_row h₂ (by decide),(monicAt_row h₁ (by decide)).2,by
      rw [← monicAt_split h₂ h₁,mul_comm q p]; exact he⟩

end
end StructureCompetition.PencilSelection
