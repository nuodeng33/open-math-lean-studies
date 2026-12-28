import WeakFiberLocal
import StructureCompetition.PencilSelection.Prefix

/-! The two free families of sextics give the sixteen upper and fifteen lower
coordinates in the full weak chart. The six old readouts are independent. -/
namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

abbrev Seven := Fin 7 → ℝ
abbrev Six := Fin 6 → ℝ
abbrev Eight := Fin 8 → ℝ
abbrev Input := Eight × (ℝ × ℝ × Seven × Seven) × (ℝ × Seven × Seven) × Six

theorem input_dim : finrank ℝ Input = 45 := by
  simp [Input,Seven,Eight,Six,Module.finrank_prod]

def head (x : Input) : Prefix :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7⟩

def short (v : Seven) := ∑ i : Fin 7, C (v i)*X^i.val

def collect (q : ℝ[X]) : Seven := fun i => q.coeff i.val

theorem short_collect {q : ℝ[X]} (h : q.natDegree ≤ 6) : short (collect q) = q := by
  unfold short collect
  rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X^i)]
  exact (q.as_sum_range_C_mul_X_pow' (n := 7) (by omega)).symm

theorem short_bound (v : Seven) : (short v).natDegree ≤ 6 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

def high (x : Input) : ℝ[X] :=
  let P := head x
  let u := x.2.1
  P.T*P.T + C u.1*(P.T*P.H) + C u.2.1*(P.H*P.H) +
    short u.2.2.1 * P.H + short u.2.2.2

def low (x : Input) : ℝ[X] :=
  let P := head x
  let u := x.2.2.1
  (P.T + C u.1*P.H + short u.2.1)*P.H + short u.2.2

def residue (x : Input) : ℝ[X] :=
  let P := head x
  let u := x.2.2.2
  C (u 0)*P.T + (C (u 1)*P.H + (C (u 2)*X^4 + C (u 3)*X^2 + C (u 4)*X)) + C (u 5)

def result (x : Input) : ℝ[X] := high x * low x + residue x
def output (r : ℝ) (x : Input) : Target := weight r (fun i => (result x).coeff i.val)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g : Z → ℝ[X]} {u : Z → ℝ}

def Smooth (p : Z → ℝ[X]) := ∀ i : ℕ, ContDiff ℝ ω (fun z => (p z).coeff i)

theorem Smooth.const (p : ℝ[X]) : Smooth (fun _ : Z => p) := fun _ => contDiff_const

theorem Smooth.C (hu : ContDiff ℝ ω u) : Smooth (fun z => Polynomial.C (u z)) := by
  intro i
  by_cases hi : i = 0
  · simp only [hi,coeff_C_zero]; exact hu
  simp only [coeff_C,ite_eq_right hi]
  exact contDiff_const

theorem Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (fun z => f z+g z) := by
  intro i
  simp only [coeff_add]
  exact (hf i).add (hg i)

theorem Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (fun z => f z-g z) := by
  intro i
  simp only [coeff_sub]
  exact (hf i).sub (hg i)

theorem Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (fun z => f z*g z) := by
  intro i
  simp only [coeff_mul]
  exact ContDiff.sum fun j _ => (hf j.1).mul (hg j.2)

theorem Smooth.short {a : Z → Seven} (ha : ContDiff ℝ ω a) :
    Smooth (fun z => WeakFiber.short (a z)) := by
  intro i
  simp only [WeakFiber.short,← lcoeff_apply,map_sum]
  exact ContDiff.sum fun j _ => (Smooth.mul
    (f:=fun z => Polynomial.C (a z j)) (Smooth.C (contDiff_pi.mp ha j))
    (Smooth.const (X^j.val))) i

theorem Smooth.collect (hf : Smooth f) : ContDiff ℝ ω (fun z => WeakFiber.collect (f z)) :=
  contDiff_pi.mpr (fun i => hf i.val)

macro "prove_rows" : tactic => `(tactic|
  (repeat' first
     | exact Smooth.const _
     | apply Smooth.C
     | apply Smooth.add
     | apply Smooth.sub
     | apply Smooth.mul
     | apply Smooth.short
   all_goals fun_prop))

theorem smooth_H : Smooth (fun x => (head x).H) := by
  unfold head Prefix.H
  prove_rows

theorem smooth_L : Smooth (fun x => (head x).L) := by
  unfold head Prefix.L quartic
  prove_rows

theorem smooth_T : Smooth (fun x => (head x).T) := smooth_H.mul smooth_L

theorem smooth_high : Smooth high := by
  unfold high
  refine ((((smooth_T.mul smooth_T).add ((Smooth.C ?_).mul (smooth_T.mul smooth_H))).add
    ((Smooth.C ?_).mul (smooth_H.mul smooth_H))).add
      ((Smooth.short ?_).mul smooth_H)).add (Smooth.short ?_)
  all_goals fun_prop

theorem smooth_low : Smooth low := by
  unfold low
  refine ((((smooth_T.add ((Smooth.C ?_).mul smooth_H)).add (Smooth.short ?_)).mul
    smooth_H).add (Smooth.short ?_))
  all_goals fun_prop

theorem smooth_residue : Smooth residue := by
  unfold residue
  refine (((Smooth.C ?_).mul smooth_T).add (((Smooth.C ?_).mul smooth_H).add
    ((((Smooth.C ?_).mul (Smooth.const _)).add ((Smooth.C ?_).mul (Smooth.const _))).add
      ((Smooth.C ?_).mul (Smooth.const _))))).add (Smooth.C ?_)
  all_goals fun_prop

theorem smooth_output (r : ℝ) : ContDiff ℝ ω (output r) := by
  have hf : ContDiff ℝ ω (fun x : Input => fun j : Fin 43 => (result x).coeff j.val) :=
    contDiff_pi.mpr fun j => ((smooth_high.mul smooth_low).add smooth_residue) j.val
  exact (weight r).contDiff.comp hf

end
end StructureCompetition.PencilSelection.WeakFiber
