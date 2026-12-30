import KSFullUnaryFaces

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open Finset
variable {M : Type} [AddCommGroup M]
variable {N P : Type} [AddCommGroup N] [AddCommGroup P]

variable (W : M →+ N →+ P)

def side (y : N) : M →+ P where
  toFun x := W x y
  map_zero' := by rw [map_zero];rfl
  map_add' _ _ := by rw [map_add];rfl

def cup (p : ℕ) (F : Word → M) (G : Word → N) (s : Word) : P :=
  W (F s) (G (advance p s))

theorem depends {p q : ℕ} {F : Word → M} {G : Word → N} (h : order p F) (t : order q G) :
    order (p+q) (cup W p F G) := by
  intro a b e
  have x := h a b (fun i u => e i (by omega))
  have y := t (advance p a) (advance p b) (fun i u => e _ (by omega))
  rw [cup,cup,x,y]

theorem leftSum {p : ℕ} {F : Word → M} (h : order p F) (G : Word → N) (s : Word) :
    (∑ i ∈ range (p+1), (-1:ℤ)^i • cup W p F G (omitAt i s)) =
      W (delta p F s) (G (advance (p+1) s)) +
       (-1:ℤ)^p • W (F s) (G (advance (p+1) s)) := by
  let H := side W (G (advance (p+1) s))
  calc
    _ = H (∑ i ∈ range (p+1), (-1:ℤ)^i • F (omitAt i s)) := by
      rw [map_sum]
      refine sum_congr rfl fun i e => ?_
      rw [map_zsmul,cup,reach p i s (by simpa using mem_range.mp e)]
      rfl
    _ = _ := by
      change _ = H (delta p F s) + (-1:ℤ)^p • H (F s)
      rw [delta,sum_range_succ _ (p+1),map_add,map_zsmul,skip h s _ (by omega),
        pow_succ,mul_neg_one,neg_smul,add_assoc,neg_add_cancel,add_zero]

theorem rightSum {p : ℕ} {F : Word → M} (h : order p F) (q : ℕ)
    (G : Word → N) (s : Word) :
    (∑ i ∈ range (q+1), (-1:ℤ)^(p+1+i) • cup W p F G (omitAt (p+1+i) s)) =
      (-1:ℤ)^p • W (F s) (delta q G (advance p s)) -
        (-1:ℤ)^p • W (F s) (G (advance (p+1) s)) := by
  rw [delta,sum_range_succ' _ (q+1),map_add,pow_zero,one_smul,head,smul_add,add_sub_cancel_right]
  rw [map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cup,skip h s _ (by omega),show p+1+i=p+(i+1) by omega,past,map_zsmul,
    pow_add,mul_smul]

theorem leibniz {p q : ℕ} {F : Word → M} (h : order p F) (G : Word → N) (s : Word) :
    delta (p+q) (cup W p F G) s =
      W (delta p F s) (G (advance (p+1) s)) +
      (-1:ℤ)^p • W (F s) (delta q G (advance p s)) := by
  rw [delta,show p+q+2=p+1+(q+1) by omega,sum_range_add,
    leftSum W h,rightSum W h]
  abel

theorem deltaNeg (p : ℕ) (F : Word → M) (s : Word) :
    delta p (-F) s = -(delta p F s) := by
  simp [delta,Finset.sum_neg_distrib]

end
end KSUnary