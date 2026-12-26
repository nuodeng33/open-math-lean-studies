module

public import TensorFrontiers.TR19.Borsuk.Deletion

/-! Product cells and the three commuting face operators modulo two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

abbrev Cell (X Y Z : Type) := List X × List Y × List Z
abbrev Form (X Y Z : Type) := Cell X Y Z → Bit

variable {X Y Z : Type}

def degree (C : Cell X Y Z) : ℕ := C.1.length + C.2.1.length + C.2.2.length

def Face (D C : Cell X Y Z) : Prop :=
  D.1.Sublist C.1 ∧ D.2.1.Sublist C.2.1 ∧ D.2.2.Sublist C.2.2 ∧
    degree D + 1 = degree C

def dx (f : Form X Y Z) (C : Cell X Y Z) : Bit :=
  cob (fun x => f (x,C.2.1,C.2.2)) C.1

def dy (f : Form X Y Z) (C : Cell X Y Z) : Bit :=
  cob (fun y => f (C.1,y,C.2.2)) C.2.1

def dz (f : Form X Y Z) (C : Cell X Y Z) : Bit :=
  cob (fun z => f (C.1,C.2.1,z)) C.2.2

def d (f : Form X Y Z) : Form X Y Z := dx f + dy f + dz f

theorem d_add (f g : Form X Y Z) : d (f+g) = d f + d g := by
  have hx : dx (f+g) = dx f + dx g := by
    funext C
    exact congrFun (cob_add (fun x => f (x,C.2.1,C.2.2))
      (fun x => g (x,C.2.1,C.2.2))) C.1
  have hy : dy (f+g) = dy f + dy g := by
    funext C
    exact congrFun (cob_add (fun y => f (C.1,y,C.2.2))
      (fun y => g (C.1,y,C.2.2))) C.2.1
  have hz : dz (f+g) = dz f + dz g := by
    funext C
    exact congrFun (cob_add (fun z => f (C.1,C.2.1,z))
      (fun z => g (C.1,C.2.1,z))) C.2.2
  unfold d
  rw [hx,hy,hz]
  ac_rfl

theorem d_faces {C : Cell X Y Z} {f : Form X Y Z}
    (h : ∀ D, Face D C → f D = 0) : d f C = 0 := by
  have hx : dx f C = 0 := by
    apply cob_faces
    intro x ha hb
    exact h _ ⟨ha,List.Sublist.refl _,List.Sublist.refl _,by simp only [degree]; omega⟩
  have hy : dy f C = 0 := by
    apply cob_faces
    intro y ha hb
    exact h _ ⟨List.Sublist.refl _,ha,List.Sublist.refl _,by simp only [degree]; omega⟩
  have hz : dz f C = 0 := by
    apply cob_faces
    intro z ha hb
    exact h _ ⟨List.Sublist.refl _,List.Sublist.refl _,ha,by simp only [degree]; omega⟩
  simp [d,hx,hy,hz]

theorem d_congr {C : Cell X Y Z} {f g : Form X Y Z}
    (h : ∀ D, Face D C → f D = g D) : d f C = d g C := by
  have he : d (f+g) C = 0 := d_faces fun D hd => by simp [h D hd]
  rw [d_add,Pi.add_apply] at he
  grind

theorem cob_through (A : Cochain Y →+ Bit) (f : List X → List Y → Bit)
    (l : List X) :
    cob (fun x => A (f x)) l = A (fun y => cob (fun x => f x y) l) := by
  induction l generalizing f with
  | nil => exact (map_zero A).symm
  | cons x l ih =>
    change A (f l) + cob (fun z => A (f (x::z))) l = _
    rw [ih (fun z y => f (x::z) y),← map_add]
    rfl

def atBoundary (x : List X) : Cochain X →+ Bit :=
  AddMonoidHom.mk' (fun g => cob g x) (fun g h => congrFun (cob_add g h) x)

theorem d_d (f : Form X Y Z) : d (d f) = 0 := by
  have hxx : dx (dx f) = 0 := by
    funext C
    exact congrFun (cob_cob (fun x => f (x,C.2.1,C.2.2))) _
  have hyy : dy (dy f) = 0 := by
    funext C
    exact congrFun (cob_cob (fun y => f (C.1,y,C.2.2))) _
  have hzz : dz (dz f) = 0 := by
    funext C
    exact congrFun (cob_cob (fun z => f (C.1,C.2.1,z))) _
  have hxy : dx (dy f) = dy (dx f) := by
    funext C
    exact cob_through (atBoundary C.2.1) (fun x y => f (x,y,C.2.2)) C.1
  have hxz : dx (dz f) = dz (dx f) := by
    funext C
    exact cob_through (atBoundary C.2.2) (fun x z => f (x,C.2.1,z)) C.1
  have hyz : dy (dz f) = dz (dy f) := by
    funext C
    exact cob_through (atBoundary C.2.2) (fun y z => f (C.1,y,z)) C.2.1
  rw [show d f = dx f + dy f + dz f from rfl,d_add,d_add]
  unfold d
  rw [hxx,hyy,hzz,hxy,hxz,hyz]
  funext C
  simp only [Pi.add_apply,Pi.zero_apply]
  grind

def pull (u : X → X) (v : Y → Y) (w : Z → Z) (f : Form X Y Z) : Form X Y Z :=
  fun C => f (C.1.map u,C.2.1.map v,C.2.2.map w)

theorem cob_map (u : X → X) (g : Cochain X) (l : List X) :
    cob g (l.map u) = cob (fun x => g (x.map u)) l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,cob_cons,ih]
    rfl

theorem pull_d (u : X → X) (v : Y → Y) (w : Z → Z) (f : Form X Y Z) :
    pull u v w (d f) = d (pull u v w f) := by
  funext C
  unfold pull
  simp only [d,dx,dy,dz,Pi.add_apply]
  rw [cob_map u,cob_map v,cob_map w]

end TensorFrontiers.TR19.Hopf
