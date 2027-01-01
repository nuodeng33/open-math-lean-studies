import CmLoop

namespace CyclicCM
open Finset
variable {I : Type} [Fintype I] (S : I ≃ I)

def left (z : I → ℤ) (i : I) := mass z - neighbors S z i
def unroll (m : ℕ) (x : I → ℤ) (t : ℤ) (i : I) :=
  t - oddPart S m (fun j => t - x j) i

theorem const_mass (t : ℤ) (x : I → ℤ) :
    mass (fun i => t - x i) = Fintype.card I * t - mass x := by
  simp [mass,sum_sub_distrib]

theorem left_mass (z : I → ℤ) :
    mass (left S z) = (Fintype.card I - 2 : ℤ) * mass z := by
  rw [show left S z = fun i => mass z - neighbors S z i by rfl,
    const_mass,neigh_mass]
  ring

theorem recover (m : ℕ) (hs : Cycle S m) (z : I → ℤ) :
    unroll S m (left S z) (mass z) = z := by
  funext i
  have h := odd_step S m z i
  rw [clock_sum S m hs] at h
  unfold unroll
  simp only [left,sub_sub_cancel,oddPart,neighbors,sum_add_distrib,
    ← Function.iterate_succ_apply',Function.iterate_succ_apply]
  simp only [oddPart, Function.iterate_succ_apply] at h
  omega

theorem build_left (m : ℕ) (hs : Cycle S m) (x : I → ℤ) (t : ℤ)
    (hx : mass x = (Fintype.card I - 2 : ℤ)*t) :
    mass (unroll S m x t) = t ∧ left S (unroll S m x t) = x := by
  let w (i : I) := t - x i
  have hw : mass w = 2*t := by
    unfold w
    rw [const_mass,hx]
    ring
  have hz : neighbors S (unroll S m x t) = w := by
    funext i
    change t - oddPart S m w i + (t - oddPart S m w (S i)) = w i
    have h := odd_step S m w i
    rw [clock_sum S m hs,hw] at h
    omega
  have h := neigh_mass S (unroll S m x t)
  rw [hz,hw] at h
  have zt : mass (unroll S m x t) = t := by omega
  exact ⟨zt,by funext i; simp [left,zt,hz,w]⟩

end CyclicCM
