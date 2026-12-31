import StarComm

namespace StarKernel

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {q : Form V} {b a u c d : V}

theorem reverse (h : Triple q b a c d) {g : V → V}
    (hg : Function.RightInverse g (three q b a c d)) :
    g = three q b a c d := by
  funext x
  calc
    g x = three q b a c d (three q b a c d (g x)) := (cube_inv h _).symm
    _ = three q b a c d x := by rw [hg x]

def comm (q : Form V) (b a u c d : V) (g k : V → V) (x : V) : V :=
  three q b a c d (three q b u c d (g (k x)))

theorem actual (h : Four q b a u c d) {g k : V → V}
    (hg : Function.RightInverse g (three q b a c d))
    (hk : Function.RightInverse k (three q b u c d))
    (he : axis b a u c d ≠ 0) :
    (∀ x, comm q b a u c d g k x =
      x + (2*q (axis b a u c d) x) • (a-u) +
      (8*q (axis b a u c d) x - 2*q (a-u) x) • axis b a u c d) ∧
    Function.Injective (fun n : ℕ => (comm q b a u c d g k)^[n] a) := by
  rw [reverse h.left hg,reverse h.right hk]
  exact ⟨loop_act h,orbit_injective h he⟩

end StarKernel
