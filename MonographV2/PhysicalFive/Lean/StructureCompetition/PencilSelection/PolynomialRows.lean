module

public import StructureCompetition.PencilSelection.ParameterImage

/-!
# Polynomial dependence in the forty-five coordinates

CUBIC-LINE.md §1. Only finite coefficient sums and products
are used before the final input translation. Keep each scalar
entry polynomial on the full parameter space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

def ParamRows (p : Parameters44 → ℝ[X]) := ∀ j, IsPoly (fun x => (p x).coeff j)

theorem coordinate (i : Fin 45) : IsPoly (fun x : Parameters44 => x i) :=
  (PMap.proj i).scalar

theorem polynomial_constant (p : ℝ[X]) : ParamRows (fun _ => p) := fun _ => .const _

variable {p q : Parameters44 → ℝ[X]} {a b c d e f : Parameters44 → ℝ}

theorem ParamRows.add (hp : ParamRows p) (hq : ParamRows q) :
    ParamRows (fun x => p x+q x) := by
  intro j
  simp only [coeff_add]
  exact (hp _).add (hq _)

theorem ParamRows.sub (hp : ParamRows p) (hq : ParamRows q) :
    ParamRows (fun x => p x-q x) := by
  intro j
  simp only [coeff_sub]
  exact (hp _).sub (hq _)

theorem ParamRows.mul (hp : ParamRows p) (hq : ParamRows q) :
    ParamRows (fun x => p x*q x) := by
  intro j
  simp only [coeff_mul]
  exact IsPoly.sum _ (fun i _ => (hp i.1).mul (hq i.2))

theorem ParamRows.scale (hp : ParamRows p) (ha : IsPoly a) :
    ParamRows (fun x => C (a x)*p x) := by
  intro j
  simp only [coeff_C_mul]
  exact ha.mul (hp _)

theorem ParamRows.square (hp : ParamRows p) : ParamRows (fun x => (p x)^2) := by
  simp only [pow_two]
  exact hp.mul hp

theorem parameter_octic : ParamRows (fun x => (parameterPrefix x).H) := by
  have m (n : ℕ) (j : Fin 45) := (polynomial_constant (X^n)).scale (coordinate j)
  exact (polynomial_constant (X^8)).add ((((((m 6 2).add (m 5 3)).add
    (m 4 4)).add (m 3 5)).add (m 2 6)).add ((polynomial_constant X).scale (coordinate 7)))

theorem parameter_quartic : ParamRows (fun x => (parameterPrefix x).L) :=
  (polynomial_constant (X^4)).add (((polynomial_constant (X^2)).scale (coordinate 0)).add
    ((polynomial_constant X).scale (coordinate 1)))

theorem parameter_twelve : ParamRows (fun x => (parameterPrefix x).T) :=
  parameter_octic.mul parameter_quartic

theorem parameter_slots (ha : IsPoly a) (hb : IsPoly b) (hc : IsPoly c) (hd : IsPoly d) :
    ParamRows (fun x => fourSlots (parameterPrefix x) (a x) (b x) (c x) (d x)) :=
  (((parameter_octic.scale ha).add ((polynomial_constant (X^4)).scale hb)).add
    ((polynomial_constant (X^2)).scale hc)).add ((polynomial_constant X).scale hd)

theorem parameter_old (ha : IsPoly a) (hb : IsPoly b) (hc : IsPoly c) (hd : IsPoly d)
    (he : IsPoly e) (hf : IsPoly f) :
    ParamRows (fun x => oldSlots (parameterPrefix x) (a x) (b x) (c x) (d x) (e x) (f x)) := by
  have hm : ParamRows (fun x => C (f x)) := by
    simpa only [mul_one] using (polynomial_constant 1).scale hf
  exact ((parameter_twelve.scale ha).add (parameter_slots hb hc hd he)).add hm

theorem parameter_residue : IsPoly (fun x => (parameterPrefix x).h) := by
  have h₁ := ((IsPoly.const 2).mul (coordinate 0))
  have h₂ := ((IsPoly.const 2).mul (coordinate 1))
  exact (((coordinate 5).sub (h₁.mul (coordinate 1))).sub
    (((coordinate 2).sub h₁).mul (coordinate 1))).sub (((coordinate 3).sub h₂).mul (coordinate 0))

end
end StructureCompetition.PencilSelection
