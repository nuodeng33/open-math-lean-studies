import StDegree
import Mathlib.Tactic.Ring

namespace FermatStretch

variable {R : Type*} [CommRing R]

structure Edge (R : Type*) where
  dL : R
  dR : R
  LL : R
  LR : R
  RL : R
  RR : R

def edgeP (z : Edge R) :=
  z.dR*(z.LL+z.LR) + z.dL*(z.RL+z.RR)
def edgeQ (z : Edge R) :=
  z.dR*(z.LL+z.RL) + z.dL*(z.LR+z.RR)
def edgeM (z : Edge R) := z.LR + z.RL
def cross (z : Edge R) := z.dL*z.LR + z.dR*z.RL

theorem edge (z : Edge R) (d : R) (h : d=z.dL+z.dR) :
    d*edgeM z + edgeQ z = 2*cross z + edgeP z := by
  rw [h,edgeM,edgeQ,cross,edgeP]
  ring

def accum (f : Edge R → R) : List (Edge R) → R
  | [] => 0
  | z::xs => f z + accum f xs

theorem seam (zs : List (Edge R)) (d : R)
    (h : ∀ z ∈ zs, d=z.dL+z.dR) :
    d*accum edgeM zs + accum edgeQ zs = 2*accum cross zs + accum edgeP zs := by
  induction zs with
  | nil => simp [accum]
  | cons z zs ih =>
    have a := edge z d (h z (by simp))
    have b := ih (fun x p => h x (List.mem_cons_of_mem z p))
    simp only [accum,mul_add]
    rw [add_add_add_comm, a, b, add_add_add_comm]

theorem elimination (zs : List (Edge R)) (d aa bx cba t : R)
    (h : ∀ z ∈ zs, d=z.dL+z.dR)
    (p : 2*d*aa + 2*cba + accum edgeP zs = 0)
    (q : 2*d*bx + 2*cba + accum edgeQ zs = 0)
    (u : 2*t=2*aa+2*bx+accum edgeM zs) :
    2*(d*t)=2*(2*d*bx+accum cross zs) := by
  have e := seam zs d h
  calc
   _ = d*(2*t) := by ring
   _ = (2*d*aa+2*cba+accum edgeP zs) -
       (2*d*bx+2*cba+accum edgeQ zs) + 4*d*bx +
       ((d*accum edgeM zs + accum edgeQ zs) - accum edgeP zs) := by
     rw [u]
     ring
   _ = _ := by rw [e,p,q]; ring

end FermatStretch
