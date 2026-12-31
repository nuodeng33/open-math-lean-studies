import CubicArrays

namespace CubicReturn

open Finset

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem decomposition (r : Root I J) (x : Leaf I K L) (y : Leaf J K L) (s : Signs I J K L) :
    link r x y s = 1 +
      edge x.a y.a (fun k l => s.w none none (some k) (some l)) +
      tri r.a x.b y.b (fun i j k => s.w (some i) (some j) (some k) none) +
      tri r.a x.c y.c (fun i j l => s.w (some i) (some j) none (some l)) +
      tri r.a x.d y.d (fun i j p => s.w (some i) (some j) (some p.1) (some p.2)) := by
  simp only [link, Fintype.sum_option, Root.val, Leaf.val, s.unit, edge, tri,
    Fintype.sum_prod_type, zero_mul, mul_zero, mul_one, one_mul, sum_const_zero, add_zero,
    zero_add, sum_add_distrib]
  ring

theorem smallTriple (r : Root I J) {x : Leaf I K L} {y : Leaf J K L} (s : Signs I J K L)
    {v w : ℝ} (hr : mass r.a = v^2) (hx : LeafNorm x v w) (hy : LeafNorm y v w)
    (hv : 0 ≤ v) :
    |link r x y s - 1| ≤ v^2 + 2*v^3 + v*w^2 := by
  have ha := smallEdge x.a y.a (fun k l => s.w none none (some k) (some l))
    (fun _ _ => s.small ..)
  have hb := smallTri r.a x.b y.b (fun i j k => s.w (some i) (some j) (some k) none)
    (fun _ _ _ => s.small ..)
  have hc := smallTri r.a x.c y.c (fun i j l => s.w (some i) (some j) none (some l))
    (fun _ _ _ => s.small ..)
  have hd := smallTri r.a x.d y.d
    (fun i j p => s.w (some i) (some j) (some p.1) (some p.2))
    (fun _ _ _ => s.small ..)
  rw [hx.a,hy.a,← pow_two] at ha
  rw [hr,hx.b,hy.b, show v^2*(v^2*v^2)=(v^3)^2 by ring] at hb
  rw [hr,hx.c,hy.c, show v^2*(v^2*v^2)=(v^3)^2 by ring] at hc
  rw [hr,hx.d,hy.d,← pow_two,← mul_pow] at hd
  apply sq_le_sq.mp at ha
  apply sq_le_sq.mp at hb
  apply sq_le_sq.mp at hc
  apply sq_le_sq.mp at hd
  rw [abs_of_nonneg (sq_nonneg v)] at ha
  rw [abs_of_nonneg (pow_nonneg hv 3)] at hb hc
  rw [abs_of_nonneg (mul_nonneg hv (sq_nonneg w))] at hd
  rw [decomposition]
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  obtain ⟨h3,h4⟩ := abs_le.mp hb
  obtain ⟨h5,h6⟩ := abs_le.mp hc
  obtain ⟨h7,h8⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CubicReturn
