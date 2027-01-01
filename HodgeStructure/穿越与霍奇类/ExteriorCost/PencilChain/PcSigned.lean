import PcWords

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {x y g : Module.End K H}

theorem by_com (a : Closed L) (h : Signed L x y) (b : g ∈ L)
    (p : g*x = 0) (q : y*g = 0) : Signed L (x*g) (g*y) := by
  rcases h with t | t
  · right
    have u := a t b
    rwa [com,add_mul,mul_add,q,p,add_zero,zero_add] at u
  · left
    have u := a t b
    rwa [com,sub_mul,mul_sub,q,p,sub_zero,zero_sub,sub_neg_eq_add] at u

theorem by_flip (h : Signed L x y) (b : Acts L g)
    (p : g*x = 0) (q : y*g = 0) : Signed L (x*g) (g*y) := by
  rcases h with t | t
  · left
    have u := L.sub_mem (b _ t) t
    rw [shift,mul_add,add_mul,p,q,zero_add,add_zero,mul_assoc,q,mul_zero,add_zero,
      add_comm] at u
    exact u
  · right
    have u := L.sub_mem (b _ t) t
    rw [shift,mul_sub,sub_mul,p,q,zero_sub,sub_zero,neg_mul,mul_assoc,q,mul_zero,
      neg_zero,add_zero,add_comm,← sub_eq_add_neg] at u
    exact u

end PencilChain
