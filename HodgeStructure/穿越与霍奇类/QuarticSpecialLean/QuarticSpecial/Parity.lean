/-!
Two determinant coordinates x,y, with the compensating elliptic exponents s,t.
Only integral arithmetic is used. No algebraicity input is assumed in Lean.
-/
namespace QuarticSpecial

def valid (x y s t : Int) := x+y+s=0 ∧ x-y+t=0
def properSlot (x y s t : Int) := (x=0 ∧ y=0) ∨ s=0 ∨ t=0
def same (x y : Int) := ∃ z : Int, x+y=2*z

theorem sides (x y s t : Int) (h : valid x y s t) :
    s= -(x+y) ∧ t= -(x-y) := by
  unfold valid at h
  omega

theorem parities (x y s t : Int) (h : valid x y s t) :
    (same x y ↔ 2 ∣ s) ∧ (same x y ↔ 2 ∣ t) := by
  have he := sides x y s t h
  unfold same
  constructor <;> constructor
  · rintro ⟨z,hz⟩
    exact ⟨-z,by omega⟩
  · rintro ⟨z,hz⟩
    exact ⟨-z,by omega⟩
  · rintro ⟨z,hz⟩
    exact ⟨y-z,by omega⟩
  · rintro ⟨z,hz⟩
    exact ⟨y-z,by omega⟩

theorem partial_invisible (x y s t : Int)
    (h : valid x y s t) (p : properSlot x y s t) : same x y := by
  have he := sides x y s t h
  unfold properSlot at p
  rcases p with p|p|p
  · exact ⟨0,by omega⟩
  · exact ⟨0,by omega⟩
  · exact ⟨x,by omega⟩

theorem add_same (x y u v : Int) (h : same x y) (e : same u v) :
    same (x+u) (y+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := e
  exact ⟨a+b,by omega⟩

theorem lattice (x y : Int) :
    same x y ↔ ∃ a b : Int, x=a+b ∧ y=a-b := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,x-z,by omega⟩
  · rintro ⟨a,b,hx,hy⟩
    exact ⟨a,by omega⟩

theorem available (x y s t : Int)
    (h : valid x y s t) (e : same x y) :
    ∃ a b : Int, x=a+b ∧ y=a-b ∧ s= -2*a ∧ t= -2*b := by
  obtain ⟨a,b,ha,hb⟩ := (lattice x y).mp e
  have ht := sides x y s t h
  exact ⟨a,b,by omega⟩

inductive generated : Int → Int → Prop where
  | atom (x y s t : Int) : valid x y s t → properSlot x y s t → generated x y
  | add (x y u v : Int) : generated x y → generated u v → generated (x+u) (y+v)

theorem generated_iff (x y : Int) : generated x y ↔ same x y := by
  constructor
  · intro h
    induction h with
    | atom x y s t h p => exact partial_invisible x y s t h p
    | add x y u v _ _ h k => exact add_same x y u v h k
  · intro h
    obtain ⟨a,b,ha,hb⟩ := (lattice x y).mp h
    have h0 := generated.atom a a (-2*a) 0 (by unfold valid; omega) (Or.inr (Or.inr rfl))
    have h1 := generated.atom b (-b) 0 (-2*b) (by unfold valid; omega) (Or.inr (Or.inl rfl))
    rw [ha, hb, Int.sub_eq_add_neg]
    exact generated.add a a b (-b) h0 h1

theorem first_class :
    valid 1 0 (-1) (-1) ∧ ¬ generated 1 0 ∧ generated 2 0 := by
  rw [generated_iff,generated_iff]
  exact ⟨by unfold valid;omega,by rintro ⟨z,hz⟩;omega,⟨1,rfl⟩⟩

end QuarticSpecial
