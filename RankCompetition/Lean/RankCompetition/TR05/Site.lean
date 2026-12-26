import RankCompetition.TR05.Lines
import RankCompetition.TR05.Geometry

/-! Three-coordinate tests work in all orders, by taking the pivot
coordinate in every other mode. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}
open Finset

structure Sites (n : Fin d → ℕ) where
  A : Fin d
  B : Fin d
  C : Fin d
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  i : Fin (n A)
  j : Fin (n B)
  k : Fin (n C)

namespace Sites

variable (s : Sites n)
def point (p : Entry n) : Entry n :=
  Function.update (Function.update (Function.update p s.A s.i) s.B s.j) s.C s.k

theorem at_A : s.point p s.A = s.i := by simp [point,s.ac,s.ab]
theorem at_B : s.point p s.B = s.j := by simp [point,s.bc]
theorem at_C : s.point p s.C = s.k := by simp [point]
theorem at_else {l} (ha : l ≠ s.A) (hb : l ≠ s.B) (hc : l ≠ s.C) :
    s.point p l = p l := by simp [point,ha,hb,hc]

theorem product3 (p : Entry n) (g : Directions n)
    (h : ∀ l, l ≠ s.A → l ≠ s.B → l ≠ s.C → g l (p l) = 1) :
    ∏ l, g l (s.point p l) = g s.A s.i * g s.B s.j * g s.C s.k := by
  have hb : s.B ∈ univ.erase s.A := mem_erase.mpr ⟨s.ab.symm,mem_univ _⟩
  have hc : s.C ∈ (univ.erase s.A).erase s.B := mem_erase.mpr ⟨s.bc.symm,
    mem_erase.mpr ⟨s.ac.symm,mem_univ _⟩⟩
  have ho : ∏ l ∈ ((univ.erase s.A).erase s.B).erase s.C, g l (s.point p l) = 1 := by
    apply prod_eq_one
    intro l hl
    simp only [mem_erase] at hl
    rw [s.at_else hl.2.2.1 hl.2.1 hl.1]
    exact h _ hl.2.2.1 hl.2.1 hl.1
  rw [←mul_prod_erase _ _ (mem_univ s.A),←mul_prod_erase _ _ hb,←mul_prod_erase _ _ hc,
    ho,mul_one,s.at_A,s.at_B,s.at_C,mul_assoc]

theorem tangent3 (p : Entry n) (g v : Directions n)
    (hg : ∀ l, g l (p l) = 1) (hv : ∀ l, v l (p l) = 0) :
    OuterVariation g v (s.point p) =
      v s.A s.i * g s.B s.j * g s.C s.k +
      g s.A s.i * v s.B s.j * g s.C s.k +
      g s.A s.i * g s.B s.j * v s.C s.k := by
  let f (l : Fin d) : Directions n := fun m i => if m = l then v m i else g m i
  let T (l : Fin d) := ∏ j, f l j (s.point p j)
  change ∑ l, T l = _
  have hb : s.B ∈ univ.erase s.A := mem_erase.mpr ⟨s.ab.symm,mem_univ _⟩
  have hc : s.C ∈ (univ.erase s.A).erase s.B := mem_erase.mpr ⟨s.bc.symm,
    mem_erase.mpr ⟨s.ac.symm,mem_univ _⟩⟩
  have ho : ∑ l ∈ ((univ.erase s.A).erase s.B).erase s.C, T l = 0 := by
    apply sum_eq_zero
    intro l hl
    simp only [mem_erase] at hl
    unfold T
    rw [←mul_prod_erase _ _ (mem_univ l),s.at_else hl.2.2.1 hl.2.1 hl.1]
    simp [f,hv]
  have ha := s.product3 p (f s.A) (fun l a _ _ => by simp [f,a,hg])
  have hb' := s.product3 p (f s.B) (fun l _ b _ => by simp [f,b,hg])
  have hc' := s.product3 p (f s.C) (fun l _ _ c => by simp [f,c,hg])
  rw [←add_sum_erase _ _ (mem_univ s.A),←add_sum_erase _ _ hb,←add_sum_erase _ _ hc,ho,add_zero]
  unfold T
  rw [ha,hb',hc']
  simp [f,s.ab,s.ac,s.bc,s.ab.symm,s.ac.symm,s.bc.symm,add_assoc]

end Sites
end Pair
end RankCompetition.TR05
