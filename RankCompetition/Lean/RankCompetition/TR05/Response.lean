import RankCompetition.TR05.Site

/-! Directional tests in scalar coordinates. These are computed on
the actual mixed boundary and are valid at every pivot point. -/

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

theorem move_pivot (x : Space p r) (l : Fin r) (j : Fin d) :
    move x l j (p j) = 0 := by simp [move]

theorem base_pivot (x : Space p r) (l : Fin r) (j : Fin d) :
    base x l j (p j) = 1 := factor_pivot (anchors p r) x l j

theorem coord_line (x z : Space p r) (i : Key p r) :
    HasDerivAt (fun t : ℝ => (x+t • z) i) (z i) 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (z i)).const_add (x i)

theorem base_line (x z : Space p r) (l : Fin r) (j : Fin d) (k : Fin (n j)) :
    HasDerivAt (fun t : ℝ => base (x+t • z) l j k) (move z l j k) 0 := by
  by_cases h : k=p j
  · subst k
    simp only [base_pivot,move_pivot]; exact hasDerivAt_const _ _
  · simp only [base,factor,anchors,h,dite_false,move]
    exact coord_line ..

theorem move_line (x z : Space p r) (l : Fin r) (j : Fin d) (k : Fin (n j)) :
    HasDerivAt (fun t : ℝ => move (x+t • z) l j k) (move z l j k) 0 := by
  by_cases h : k=p j
  · subst k
    simp only [move_pivot]; exact hasDerivAt_const _ _
  · simp only [move,h,dite_false]
    exact coord_line ..

def ordinary (a b : Fin r) := (univ.erase a).erase b

namespace Sites
variable (s : Sites n)

def triple (x y z dx dy dz : ℝ) := (dx*y+x*dy)*z+x*y*dz

def simple (x z : Space p r) (l : Fin r) :=
  let g := base x l
  let v := move z l
  z (time p l) * (g s.A s.i * g s.B s.j * g s.C s.k) +
    x (time p l) * triple (g s.A s.i) (g s.B s.j) (g s.C s.k)
      (v s.A s.i) (v s.B s.j) (v s.C s.k)

def mixed (a b : Fin r) (x z : Space p r) :=
  let g := base x b
  let v := move x a
  let u := move z b
  let w := move z a
  triple (v s.A s.i) (g s.B s.j) (g s.C s.k) (w s.A s.i) (u s.B s.j) (u s.C s.k) +
  triple (g s.A s.i) (v s.B s.j) (g s.C s.k) (u s.A s.i) (w s.B s.j) (u s.C s.k) +
  triple (g s.A s.i) (g s.B s.j) (v s.C s.k) (u s.A s.i) (u s.B s.j) (w s.C s.k)

theorem simple_deriv (x z : Space p r) (l : Fin r) :
    HasDerivAt (fun t : ℝ => summands (anchors p r) (x+t • z) l (s.point p))
      (s.simple x z l) 0 := by
  have h := (coord_line x z (time p l)).fun_mul (((base_line x z l s.A s.i).fun_mul
    (base_line x z l s.B s.j)).fun_mul (base_line x z l s.C s.k))
  have he (t : ℝ) := s.product3 p (base (x+t • z) l)
    (fun _ _ _ _ => base_pivot ..)
  change HasDerivAt (fun t : ℝ => (x+t • z) (time p l) *
    ∏ j, base (x+t • z) l j (s.point p j)) _ _
  simp_rw [he]
  simpa only [zero_smul,add_zero,simple,triple] using h

theorem mixed_deriv (a b : Fin r) (x z : Space p r) :
    HasDerivAt (fun t : ℝ => OuterVariation (base (x+t • z) b)
      (move (x+t • z) a) (s.point p)) (s.mixed a b x z) 0 := by
  have f := base_line x z b
  have g := move_line x z a
  have h₁ := ((g s.A s.i).fun_mul (f s.B s.j)).fun_mul (f s.C s.k)
  have h₂ := ((f s.A s.i).fun_mul (g s.B s.j)).fun_mul (f s.C s.k)
  have h₃ := ((f s.A s.i).fun_mul (f s.B s.j)).fun_mul (g s.C s.k)
  have he (t : ℝ) := s.tangent3 p (base (x+t • z) b) (move (x+t • z) a)
    (base_pivot _ _) (move_pivot _ _)
  simp_rw [he]
  simpa only [zero_smul,add_zero,mixed,triple] using (h₁.fun_add h₂).fun_add h₃

theorem response (hab : a ≠ b) (x z : Space p r)
    (hz : ∀ q, HasDerivAt (fun t : ℝ => boundary a b (x+t • z) q) 0 0) :
    s.mixed a b x z + (s.simple x z b + ∑ l ∈ ordinary a b, s.simple x z l) = 0 := by
  have h := (s.mixed_deriv a b x z).fun_add ((s.simple_deriv x z b).fun_add
    (HasDerivAt.fun_sum (u:=ordinary a b)
      (A:=fun l (t : ℝ) => summands (anchors p r) (x+t • z) l (s.point p))
      (A':=s.simple x z) (fun l _ => s.simple_deriv x z l)))
  apply HasDerivAt.unique _ (hz (s.point p))
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  let y := x+t • z
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  have he : boundary a b y = OuterVariation (base y b) (move y a) +
      (summands (anchors p r) y b + ∑ l ∈ ordinary a b, summands (anchors p r) y l) := by
    unfold boundary ordinary
    rw [←add_sum_erase _ _ (mem_univ a),←add_sum_erase _ _ hb]
    simp only [ite_true,ite_eq_right hab.symm]
    congr 2
    refine sum_congr rfl ?_
    intro l hl
    simp [(mem_erase.mp (mem_erase.mp hl).2).1]
  change boundary a b y (s.point p) = _
  rw [he]
  simp [y]

end Sites
end Pair
end RankCompetition.TR05
