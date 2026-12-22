module

public import StructureCompetition.PencilSelection.SevenWindow

/-!
# Every finite list of real readout requests has a semialgebraic feasibility set

PAIR-OBSTRUCTION.md §6. Quantification is over both actual
operands, all the old outputs and the scalars for the one new
gate. Arbitrary sharing, redundancies and cancellations remain
permitted in the recurrence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [Finite ι]

theorem term_test {x : E → SevenWindow} (hx : PMap x) (n : ℕ) :
    IsPoly (fun u => term (x u) n) := by
  by_cases hn : n < 129
  · simp only [term,dite_eq_left hn]
    exact ((PMap.proj _).comp hx).scalar
  simp only [term,dite_eq_right hn]
  exact .const _

theorem convolution_test {x y : E → SevenWindow} (hx : PMap x) (hy : PMap y)
    (j : Fin 129) : IsPoly (fun u => convolution (x u) (y u) j) :=
  IsPoly.sum (Finset.range (j.val+1)) (z := fun i u => term (x u) i*term (y u) (j.val-i))
    (fun i _ => (term_test hx i).mul (term_test hy _))

theorem semi_combines {x : E → ι → SevenWindow} {y : E → Incoming ι → SevenWindow}
    {c : E → ι → ℝ} (hx : PMap x) (hy : PMap y) (hc : PMap c) :
    Semi (fun u => Combines (x u) (y u) (c u)) := by
  unfold Combines
  refine Semi.all_finite (fun i => Semi.all_finite (fun j => ?_))
  have hi := ((PMap.proj j).comp ((PMap.proj i).comp hx)).scalar
  have hj := ((PMap.proj j).comp ((PMap.proj (some (some i))).comp hy)).scalar
  have hg := convolution_test ((PMap.proj none).comp hy) ((PMap.proj (some none)).comp hy) j
  exact hi.eq (hj.add (((PMap.proj i).comp hc).scalar.mul hg))

theorem semi_readable (n : ℕ) : Semi (fun x : ι → SevenWindow => Readable n x) := by
  induction n generalizing ι with
  | zero =>
    refine Semi.congr (P := fun x : ι → SevenWindow =>
      ∀ i, ∀ j : Fin 129, 1 < j.val → x i j = 0) ?_ (fun _ => readable_zero.symm)
    refine Semi.all_finite (fun i => Semi.all_finite (fun j => ?_))
    exact (Semi.const _).imp (((PMap.proj j).comp (PMap.proj i)).scalar.zero)
  | succ n ih =>
    let U := ((ι → SevenWindow) × (Incoming ι → SevenWindow)) × (ι → ℝ)
    have hx : PMap (fun u : U => u.1.1) := PMap.fst.comp PMap.fst
    have hy : PMap (fun u : U => u.1.2) := PMap.snd.comp PMap.fst
    have hc : PMap (fun u : U => u.2) := PMap.snd
    have h := ((ih (ι := Incoming ι)).preimage hy).and (semi_combines hx hy hc)
    exact h.exists_vector.exists_vector.congr (fun _ => readable_succ.symm)

end
end StructureCompetition.PencilSelection
