import PivotFour

namespace Pivot
variable {R : Type*} [CommRing R]

structure Supply (R : Type*) [CommRing R] where
  hit : R → R → R → R → Prop
  plus : ∀ {x y v c x' y' v' c'}, hit x y v c → hit x' y' v' c' →
      hit (x+x') (y+y') (v+v') (c+c')
  scale : ∀ {x y v c} (a : R), hit x y v c → hit (a*x) (a*y) (a*v) (a*c)

variable {P : Supply R} {x y v c x' y' v' c' : R}

theorem take_out (h : P.hit x y v c) (g : P.hit x' y' v' c') :
    P.hit (x-x') (y-y') (v-v') (c-c') := by
  simpa [sub_eq_add_neg] using P.plus h (P.scale (-1) g)

theorem rewrite_hit (h : P.hit x y v c) (ex : x=x') (ey : y=y')
    (ev : v=v') (ec : c=c') : P.hit x' y' v' c' := by
  rwa [←ex,←ey,←ev,←ec]

def legal (m a b x y v c : R) : Prop := m ∣ a*x+b*y+5*v+10*c

def sound (P : Supply R) (m a b : R) : Prop :=
  ∀ {x y v c}, P.hit x y v c → legal m a b x y v c

def covers (P : Supply R) (m a b : R) : Prop :=
  ∀ {x y v c}, legal m a b x y v c → P.hit x y v c

theorem gap {m a b : R} (ok : legal m a b x y v c) (ok' : legal m a b x' y' v' c') :
    legal m a b (x-x') (y-y') (v-v') (c-c') := by
  obtain ⟨i,hi⟩ := ok
  obtain ⟨j,hj⟩ := ok'
  refine ⟨i-j,?_⟩
  linear_combination hi - hj

end Pivot
