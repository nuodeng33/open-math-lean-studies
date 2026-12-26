module

public import RankCompetition.TR05.TwinTriple
public import RankCompetition.TR05.TwinNonzero

/-!
Logarithmic input and velocity corrections. Along the third
factor the second coefficient is the base and the first the velocity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

open Block Growth Mixed
variable {n : Fin 3 → ℕ} {k : ℕ}

variable (z w : Row n D) (d : D)

def input : Input n univ :=
  (pack (z.1 d).1.1 (z.1 d).2.1 (fun c => (z.2 d c).2),
    pack (fun x => (z.1 d).1.2 x / (z.1 d).1.1 x)
      (fun y => (z.1 d).2.2 y / (z.1 d).2.1 y)
      (fun c => (z.2 d c).1 / (z.2 d c).2))

theorem nonzero (h : Clean z d) : Nonvanishing (input z d).1 :=
  pack_clean _ _ _ h.1 h.2.1 h.2.2

def adjust (a a' x v : ℝ) := v / a - a' / a * (x / a)

def changeData : Aux n univ :=
  ((0,pack
    (fun x => adjust ((z.1 d).1.1 x) ((z.1 d).1.2 x) ((w.1 d).1.1 x) ((w.1 d).1.2 x))
    (fun y => adjust ((z.1 d).2.1 y) ((z.1 d).2.2 y) ((w.1 d).2.1 y) ((w.1 d).2.2 y))
    (fun c => adjust (z.2 d c).2 (z.2 d c).1 (w.2 d c).2 (w.2 d c).1)),
    pack (fun x => (w.1 d).1.1 x / (z.1 d).1.1 x)
      (fun y => (w.1 d).2.1 y / (z.1 d).2.1 y)
      (fun c => (w.2 d c).2 / (z.2 d c).2))

theorem scalar_motion (a a' b b' c c' x x' y y' u u' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a*b*c * (adjust a a' x x' + adjust b b' y y' + adjust c c' u u') +
      (a'/a + b'/b + c'/c) * (a*b*c * (x/a + y/b + u/c)) =
    (u'*(a*b) + u*(a'*b + a*b')) + c'*(x*b + a*y) +
      c*(x'*b + a*y' + x*b' + a'*y) := by
  unfold adjust
  field_simp
  ring

theorem wide_entry (h : Clean z d) (q : Index n) :
    wide (input z d) (changeData z w d) (atCell q) =
      entry (z.1 d) (w.1 d) (z.2 d q.1) (w.2 d q.1) q.2.1 q.2.2 := by
  change prodCell (input z d).1 (atCell q) * (0 + ell (changeData z w d).1.2 (atCell q)) +
    ell (input z d).2 (atCell q) *
      (prodCell (input z d).1 (atCell q) * (0 + ell (changeData z w d).2 (atCell q))) = _
  simp only [input,changeData,prod_pack,ell_pack,zero_add]
  exact scalar_motion _ _ _ _ _ _ _ _ _ _ _ _ (h.1 _) (h.2.1 _) (h.2.2 _)

end RankCompetition.TR05.Twin
