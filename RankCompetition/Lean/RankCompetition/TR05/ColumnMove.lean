module

public import RankCompetition.TR05.ColumnOpen

/-!
Move one pair at a time. The derivative of a column combination in
a velocity direction gives a Hessian, and changing the base as well
gives an additional third derivative.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable {S : Finset P} {i : P}

def shift (i : P) (a b : Pt K) : Nodes P Y K := (Pi.single i (a,b),0)

def variation (x : Pt K × Pt K) (u : Duo K) (a b : Pt K) (q : Q) : ℝ :=
  u.1.1 * C.der x.1 a q + C.hess x.1 u.1.2 a q +
  (C.hess x.1 b u.2.2 q + third (C.mask q) x.1 x.2 u.2.2 a)

theorem doublet_line [Fintype Q] (x : Pt K × Pt K) (u : Duo K) (a b : Pt K) :
    HasDerivAt (fun s : ℝ => doublet C (x + s • (a,b)) u)
      (variation C x u a b) 0 := by
  apply hasDerivAt_pi.mpr
  intro q
  exact (((C.val_line x.1 a q).const_mul u.1.1).fun_add
    (first_line (C.mask q) x.1 a u.1.2)).fun_add
    (second_line (C.mask q) x.1 a x.2 b u.2.2)

theorem column_line [Fintype Q] (hi : i ∈ S) (z : Nodes P Y K)
    (u : Weights P Y K) (a b : Pt K) :
    HasDerivAt (fun s : ℝ => columns C S (z+s • shift i a b) u)
      (variation C (z.1 i) (u.1 i) a b) 0 := by
  let v (s : ℝ) := z + s • shift i a b
  let r := variation C (z.1 i) (u.1 i) a b
  have hj (j : P) :
      HasDerivAt (fun s : ℝ => block C S (v s) j (u.1 j)) (if j = i then r else 0) 0 := by
    by_cases h : j = i
    · subst j
      have he (s : ℝ) : (v s).1 i = z.1 i + s • (a,b) := by simp [v,shift]
      simp only [block,ite_eq_left hi,he,ite_true]
      exact doublet_line C _ _ _ _
    have he (s : ℝ) : (v s).1 j = z.1 j := by simp [v,shift,h]
    simp only [block,he,ite_eq_right h]
    exact hasDerivAt_const _ _
  have hl := HasDerivAt.fun_sum (u:=univ)
    (A:=fun j (s : ℝ) => block C S (v s) j (u.1 j))
    (A':=fun j => if j=i then r else 0) (fun j _ => hj j)
  have he (s : ℝ) : (v s).2 = z.2 := by simp [v,shift]
  change HasDerivAt (fun s => columns C S (v s) u) r 0
  simp only [columns_apply,he]
  simpa using hl.add_const (∑ j, tangent C (z.2 j) (u.2 j))

theorem velocity_line [Fintype Q] (hi : i ∈ S) (z : Nodes P Y K)
    (u : Weights P Y K) (b : Pt K) :
    HasDerivAt (fun s : ℝ => columns C S (z+s • shift i 0 b) u)
      (C.hess (z.1 i).1 b (u.1 i).2.2) 0 := by
  have he : variation C (z.1 i) (u.1 i) 0 b = C.hess (z.1 i).1 b (u.1 i).2.2 := by
    ext q; simp [variation,third_zero]
  rw [← he]
  exact column_line C hi z u 0 b

omit [Fintype P] [Fintype Y] in
theorem cubic_motion [Fintype Q] (z : Nodes P Y K) (i : P) (b : Pt K) :
    HasDerivAt (fun s : ℝ => cubic C ((z + s • shift i 0 b).1 i))
      (fun q => 3 * third (C.mask q) (z.1 i).1 (z.1 i).2 (z.1 i).2 b) 0 := by
  apply hasDerivAt_pi.mpr
  intro q
  simpa [cubic,shift] using cubic_line (C.mask q) (z.1 i).1 (z.1 i).2 b

end RankCompetition.TR05.Confluence
