import TransitQuadratic

namespace Transit

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (Q : Form R V)

def pairs (Q : Form R V) (x y : V) : Prop :=
    Q.q x=0 ∧ Q.q y=0 ∧ Q.b x y=1

def hasPlane (Q : Form R V) : Prop := ∃ x y, pairs Q x y

theorem adjust (x y : V) (hx : Q.q x=0) (h : Q.b x y=1) :
    pairs Q x (y+(-Q.q y) • x) := by
  refine ⟨hx,?_,?_⟩
  · rw [pencil,Q.sym y,h,hx]
    ring
  · rw [b_add,b_mul,diagonal,hx,h]
    ring

theorem plane_iff : hasPlane Q ↔ ∃ x y, Q.q x=0 ∧ Q.b x y=1 := by
  constructor
  · rintro ⟨x,y,hx,_,h⟩
    exact ⟨x,y,hx,h⟩
  · rintro ⟨x,y,hx,h⟩
    exact ⟨x,_,adjust Q x y hx h⟩

theorem paired_translate {e f : V} (h : pairs Q e f) (x : V) :
    ∃ a b : R, Q.q (x+(a • e+b • f))=0 ∧ Q.b (x+(a • e+b • f)) f=1 := by
  let a := 1-Q.b x f
  let y := x+a • e
  have hy : Q.b y f=1 := by
    unfold y a
    rw [Q.add,Q.mul,h.2.2]
    ring
  refine ⟨a,-Q.q y,?_,?_⟩
  · rw [←add_assoc,pencil,hy,h.2.1]
    ring
  · rw [←add_assoc,Q.add,hy,Q.mul,diagonal,h.2.1]
    ring

end Transit
