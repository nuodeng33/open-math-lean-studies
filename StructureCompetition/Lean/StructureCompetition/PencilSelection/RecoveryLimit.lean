module

public import StructureCompetition.PencilSelection.RecoveredSpace

/-!
# Coefficientwise limits of recovered prefixes

PAIR-OBSTRUCTION.md §4. All ten readouts have fixed row
indices. The inverse is continuous without bounding any original
operands, weights or eliminations in a competing program.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {p q : ℕ → ℝ[X]} {f g : ℝ[X]}

theorem recovery_limits (hp : CoeffLimit p f) (hq : CoeffLimit q g) :
    CoeffLimit (fun n => recoveredH (p n) (q n)) (recoveredH f g) ∧
    CoeffLimit (fun n => recoveredT (p n) (q n)) (recoveredT f g) := by
  have hs := (hp 22).div_const (2:ℝ)
  have ht := (hp 21).div_const (2:ℝ)
  have hk := ((hp 19).sub ((hs.const_mul 2).mul ht)).div_const 2
  have hj := (hp 20).sub (hs.pow 2)
  have hu := (hq 18).sub hs
  have hv := (hq 17).sub ht
  have hw := (((hq 15).sub hk).sub (hs.mul hv)).sub (ht.mul hu)
  have ha := (((hp 18).sub (ht.pow 2)).sub (hj.mul (hs.add hu))).div_const 2
  have hb := (((hp 17).sub ((hs.const_mul 2).mul hk)).sub (hj.mul (ht.add hv))).div_const 2
  have hh := ((hk.add hw).add (hs.mul hv)).add (ht.mul hu)
  have hc := ((((hp 15).sub ((hs.const_mul 2).mul hb)).sub
    ((ht.const_mul 2).mul ha)).sub (hj.mul hh)).div_const 2
  refine ⟨?_,?_⟩
  · exact (((limit_const (X^8)).add ((limit_const (X^6)).C_mul hu)).add
      ((limit_const (X^5)).C_mul hv)).add ((limit_const (X^3)).C_mul hw)
  exact ((((((limit_const (X^12)).add ((limit_const (X^10)).C_mul hs)).add
    ((limit_const (X^9)).C_mul ht)).add ((limit_const (X^7)).C_mul hk)).add
    ((limit_const (X^6)).C_mul ha)).add ((limit_const (X^5)).C_mul hb)).add
    ((limit_const (X^3)).C_mul hc)

theorem recovered_basis_limits {P : Prefix} {F G : ℝ[X]}
    (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hp : CoeffLimit p F) (hq : CoeffLimit q G) :
    ∃ H T, P.V = basisSpace H T ∧
      CoeffLimit (fun n => recoveredH (p n) (q n)) H ∧
      CoeffLimit (fun n => recoveredT (p n) (q n)) T :=
  ⟨_,_,(recovered_weak hs hf hg).symm,recovery_limits hp hq⟩

end
end StructureCompetition.PencilSelection
