module

public import TaperedConstruction.Tail

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Rows

/-- All costs, including fixed powers, shifts, base subtraction and the final block. -/
def budget (p : Widths) (s n k : ℕ) (l : List Row) :=
  p.N s + s*(15*k+1) + cost k l + n + 3*k + 1

variable {p : Widths} {s n k r m z : ℕ} {l : List Row}

theorem Fits.through (h : Fits p s z 0 l) (hr : r ≤ 2^k) (hc : p.cap s ≤ r)
    (he : length p l + z = r) (hz : z = n*p.w 0) (hm : budget p s n k l ≤ m) :
    Through m r := by
  obtain ⟨V,bv,hv,P,hP,center⟩ := h.realize hr hc he.le
  have hd := tail_degree r (length p l)
  obtain ⟨U,bu,hu⟩ := tail_horner (n := n) (r := r) hv (hd.trans (by omega)) (by omega)
  have b := Base.start.transport (bv.include.trans bu.include)
  obtain ⟨W,bw,hw⟩ := b.power (show length p l ≤ r by omega) hr
  have x : Usable W (length p l) (X^(length p l)) := ⟨hw,(natDegree_X_pow _).le⟩
  have y : Usable W (r-length p l) (tailBlock r (length p l)) :=
    ⟨bw.include hu,hd⟩
  have hq : length p l + (r-length p l) ≤ r := by omega
  obtain ⟨T,bt,hT⟩ := x.product y hq
  have build : Build r (start _) m T :=
    ((((bv.then_do bu).then_do bw).then_do bt)).weaken hm
  have final := (hP.transport ((bu.include.trans bw.include).trans bt.include)).add (hT.weaken hq)
  apply build.true_output final.mem final.degree
  · rw [origin_add,center.zero,origin_mul,tail_origin,mul_zero,zero_add]
  intro j
  rw [variation_add,final_shift]
  rcases lt_or_ge j.val (length p l) with lt|le
  · rw [ite_eq_right lt.not_ge,add_zero]
    exact center.low j lt
  rw [center.high j le,zero_add,ite_eq_left le]
  exact Starts.monomial _

theorem Fits.real_lower (h : Fits p s z 0 l) (hr : r ≤ 2^k) (hc : p.cap s ≤ r)
    (he : length p l + z = r) (hz : z = n*p.w 0) (hm : budget p s n k l ≤ m) :
    r ≤ AlgebraicBoundary.d m :=
  (h.through hr hc he hz hm).le_boundary.1

end Rows
end
end MultiplicationBudget.TaperedConstruction
