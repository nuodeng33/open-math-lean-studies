module

public import TensorFrontiers.TR19.Borsuk.Deletion

/-! Three signed labels and the parity identities on edges, triangles and tetrahedra. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

abbrev Label := Fin 3 × Bit

variable {X : Type} [Neg X]

def flip (x : Label) : Label := (x.1,1+x.2)

def Compatible (x y : Label) : Prop := x.1 = y.1 → x = y

structure Valid (L : X → Label) (l : List X) : Prop where
  odd : ∀ x ∈ l, L (-x) = flip (L x)
  same : ∀ x ∈ l, ∀ y ∈ l, Compatible (L x) (L y)

def edgeBit (x y : Label) : Bit :=
  if x.1 < y.1 then x.2 * (x.2 + y.2)
  else if y.1 < x.1 then y.2 * (x.2 + y.2)
  else 0

theorem edge_comm (x y : Label) : edgeBit x y = edgeBit y x := by
  unfold edgeBit
  split_ifs <;> first | rfl | omega | rw [add_comm x.2 y.2]

@[simp] theorem edge_self (x : Label) : edgeBit x x = 0 := by simp [edgeBit]

theorem edge_flip (x y : Label) (h : Compatible x y) :
    edgeBit x y + edgeBit (flip x) (flip y) = y.2 + x.2 := by
  rcases lt_trichotomy x.1 y.1 with hlt|heq|hgt
  · simp only [edgeBit,flip,hlt,ite_true]
    grind
  · rw [h heq]
    simp
  simp only [edgeBit,flip,not_lt_of_ge hgt.le,hgt,ite_true,ite_false]
  grind

def boundary (x y z : Label) : Bit := edgeBit y z + (edgeBit x z + edgeBit x y)

def triBit (x y z : Label) : Bit := (x.2+y.2+z.2) * boundary x y z

theorem tri_swap (x y z : Label) : triBit x y z = triBit y x z := by
  unfold triBit boundary
  rw [edge_comm y x]
  ac_rfl

theorem tri_swap' (x y z : Label) : triBit x y z = triBit x z y := by
  unfold triBit boundary
  rw [edge_comm y z]
  ac_rfl

@[simp] theorem tri_self (x y : Label) : triBit x x y = 0 := by
  simp [triBit,boundary]

@[simp] theorem tri_self' (x y : Label) : triBit x y x = 0 := by
  rw [tri_swap',tri_self]

@[simp] theorem tri_self'' (x y : Label) : triBit y x x = 0 := by
  rw [tri_swap,tri_self']

theorem tri_flip {x y z : Label} (hxy : Compatible x y) (hxz : Compatible x z)
    (hyz : Compatible y z) : triBit x y z + triBit (flip x) (flip y) (flip z) =
    boundary x y z := by
  have he : boundary (flip x) (flip y) (flip z) = boundary x y z := by
    have a := edge_flip x y hxy
    have b := edge_flip x z hxz
    have c := edge_flip y z hyz
    unfold boundary
    grind
  unfold triBit
  rw [he,← add_mul]
  rw [show x.2+y.2+z.2+((flip x).2+(flip y).2+(flip z).2)=1 by
    simp only [flip]; grind,one_mul]

def g₀ (L : X → Label) : Cochain X
  | [x] => (L x).2
  | _ => 0

def g₁ (L : X → Label) : Cochain X
  | [x,y] => edgeBit (L x) (L y)
  | _ => 0

def g₂ (L : X → Label) : Cochain X
  | [x,y,z] => triBit (L x) (L y) (L z)
  | _ => 0

variable {L : X → Label} {l : List X}

theorem edge_eq (h : Valid L l) (hl : l.length = 2) :
    (cob (g₀ L) + (g₁ L + antipode (g₁ L))) l = 0 := by
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hl
  have hxy := h.same x (by simp) y (by simp)
  simp only [Pi.add_apply,cob_cons,cob_nil,add_zero,antipode,List.map_cons,
    List.map_nil,push,g₀,g₁,h.odd x (by simp),h.odd y (by simp),edge_flip _ _ hxy,twice]

theorem tri_eq (h : Valid L l) (hl : l.length = 3) :
    (cob (g₁ L) + (g₂ L + antipode (g₂ L))) l = 0 := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hl
  have he := tri_flip (h.same x (by simp) y (by simp))
    (h.same x (by simp) z (by simp)) (h.same y (by simp) z (by simp))
  simp only [Pi.add_apply,cob_cons,cob_nil,add_zero,antipode,List.map_cons,
    List.map_nil,push,g₁,g₂,h.odd x (by simp),h.odd y (by simp),h.odd z (by simp),he]
  exact twice _

theorem tetra_eq (h : Valid L l) (hl : l.length = 4) :
    cob (g₂ L) l = 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hl
  have e : (L a).1 = (L b).1 ∨ (L a).1 = (L c).1 ∨ (L a).1 = (L d).1 ∨
      (L b).1 = (L c).1 ∨ (L b).1 = (L d).1 ∨ (L c).1 = (L d).1 := by omega
  simp only [cob_cons,cob_nil,add_zero,push,g₂]
  rcases e with h₁|h₁|h₁|h₁|h₁|h₁
  · rw [h.same a (by simp) b (by simp) h₁]
    simp
  · rw [h.same a (by simp) c (by simp) h₁,tri_swap (L b) (L c) (L d)]
    simp
  · rw [h.same a (by simp) d (by simp) h₁,tri_swap (L d) (L b) (L c),
      tri_swap' (L b) (L d) (L c)]
    simp
  · rw [h.same b (by simp) c (by simp) h₁]
    simp
  · rw [h.same b (by simp) d (by simp) h₁,tri_swap' (L a) (L c) (L d)]
    simp
  rw [h.same c (by simp) d (by simp) h₁]
  simp

end TensorFrontiers.TR19.Borsuk
