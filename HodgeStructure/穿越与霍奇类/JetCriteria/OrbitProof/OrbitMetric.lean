import OrbitTurn

namespace OrbitMetric

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  (g : M →+ M →+ N) (r s : M →+ M)
  (x y : M)

theorem three (inv : ∀ a b, g (r a) (r b)=g a b)
    (rot : r (r (r y))=y) (tr : y+r y+r (r y)=0) :
    g (r x-r (r x)) (r y-r (r y))=g x y + g x y + g x y := by
  have h : g (r (r x)) (r y)=g x (r (r y)) := by
    rw [inv,← inv x (r (r y)),rot]
  have hx : g x (r (r y))=-(g x y+g x (r y)) := by
    have := congrArg (g x) tr
    rw [map_add,map_add,map_zero] at this
    exact (neg_eq_of_add_eq_zero_right this).symm
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [h,inv,inv,inv,inv,hx]
  abel

theorem weighted (inv : ∀ a b, g (r a) (r b)=g a b)
    (rot : r (r (r y))=y) (tr : y+r y+r (r y)=0)
    (fixx : s x=x) (fixy : s y=y) (d : ∀ a, s (r a)=r (r (s a))) :
    g (r x-s (r x)) (r y-s (r y))=g x y + g x y + g x y := by
  rw [OrbitTurn.twist s r x fixx d,OrbitTurn.twist s r y fixy d]
  exact three g r x y inv rot tr

end OrbitMetric