module
public import NineRawDerivative

/-! Smooth recovery of the centered slots through the single affine pivot. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem realize_diff {x : Vec} (hx : AffineB.h x ≠ 0) :
    DifferentiableAt ℝ realize x := by
  have nz : AffineB.guard (AffineB.decode x).1.u (AffineB.decode x).1.k
      (AffineB.decode x).1.l ≠ 0 := hx
  simp only [AffineB.guard,AffineB.decode] at nz
  let r := fun u : Vec => AffineB.backwards (AffineB.decode u).1
  let t := fun u : Vec => AffineB.undo (r u) (AffineB.decode u).2
  change DifferentiableAt ℝ (fun u => ![0,(r u).o.a,(r u).o.b,(r u).o.c,(r u).a.x,
    (r u).a.y,(r u).a.z,(r u).l,(r u).k,(t u).e.1.1,
    (t u).e.1.2,(t u).e.2,(t u).g,(r u).j.1.1,(r u).j.1.2,
    (r u).j.2,(t u).t.1.1,(t u).t.1.2,(t u).t.2,(t u).w,
    (r u).c₀,(r u).b.1.1,(r u).b.1.2,(r u).b.2,(r u).a.b,
    (t u).c,(t u).r.1.1,(t u).r.1.2,(t u).r.2,(t u).m,
    (t u).n,(r u).d₀,1]) x
  apply differentiableAt_pi.mpr
  simp only [Fin.forall_iff_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  simp only [t,r,AffineB.undo,AffineB.backwards,AffineB.tail,AffineB.adjustLow,AffineB.solve,
      AffineB.removeHigh,AffineB.head,AffineB.build,AffineB.guard,AffineB.decode,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      smul_eq_mul]
  repeat' apply And.intro
  all_goals fun_prop (disch := first | exact nz | norm_num)

theorem slice_diff {s : ℝ} {x : Vec} (hs : s ≠ 0) (hx : delta x ≠ 0) :
    DifferentiableAt ℝ (fun u => realize (input s u)) x := by
  have hn : AffineB.h (input s x) ≠ 0 := by
    rw [rescaled_guard]
    exact mul_ne_zero (pow_ne_zero _ hs) hx
  have di : DifferentiableAt ℝ (input s) x := by unfold input; fun_prop
  exact (realize_diff hn).comp x di

#print axioms slice_diff
end
end MultiplicationBudget.Nine
