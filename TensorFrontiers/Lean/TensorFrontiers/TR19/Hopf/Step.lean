module

public import TensorFrontiers.TR19.Hopf.Cells

/-! One parity cochain per scalar constraint, multiplied by its sign and differentiated at the next step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

abbrev Character := Bool × Bool × Bool

structure Mark (X Y Z : Type) where
  rule : Character
  sign : X → Y → Z → Bit

variable {X Y Z : Type} {C D : Cell X Y Z}

def Populated (C : Cell X Y Z) := C.1 ≠ [] ∧ C.2.1 ≠ [] ∧ C.2.2 ≠ []

theorem Face.populated (h : Face D C) (hD : Populated D) : Populated C := by
  refine ⟨fun a => hD.1 ?_,fun a => hD.2.1 ?_,fun a => hD.2.2 ?_⟩
  · have h1 := h.1.length_le
    simp [a] at h1
    exact h1
  · have h2 := h.2.1.length_le
    simp [a] at h2
    exact h2
  have h3 := h.2.2.1.length_le
  simp [a] at h3
  exact h3

open scoped Classical in
def base : Form X Y Z := fun C => if Populated C then 1 else 0

def anchor (m : Mark X Y Z) : Form X Y Z
  | (x::_,y::_,z::_) => m.sign x y z
  | _ => 0

def value : List (Mark X Y Z) → Form X Y Z
  | [] => base
  | m::ms => d (anchor m * value ms)

theorem value_empty (ms : List (Mark X Y Z)) (he : ¬Populated C) : value ms C = 0 := by
  induction ms generalizing C with
  | nil => simp [value,base,he]
  | cons m ms ih =>
    apply d_faces
    intro D hD
    rw [Pi.mul_apply,ih (mt hD.populated he),mul_zero]

theorem base_closed (hl : degree C = 4) : d (base : Form X Y Z) C = 0 := by
  by_cases h : Populated C
  · obtain ⟨x,y,z⟩ := C
    simp only [degree,Populated] at hl h
    cases x with
    | nil => simp at h
    | cons x xs =>
      cases y with
      | nil => simp at h
      | cons y ys =>
        cases z with
        | nil => simp at h
        | cons z zs =>
          simp only [List.length_cons] at hl
          have e : (xs.length=1 ∧ ys=[] ∧ zs=[]) ∨ (xs=[] ∧ ys.length=1 ∧ zs=[]) ∨
              (xs=[] ∧ ys=[] ∧ zs.length=1) := by
            simp only [← List.length_eq_zero_iff]
            omega
          rcases e with ⟨ex,rfl,rfl⟩ | ⟨rfl,ey,rfl⟩ | ⟨rfl,rfl,ez⟩
          · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ex
            simp [d,dx,dy,dz,cob_cons,push,base,Populated]
          · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ey
            simp [d,dx,dy,dz,cob_cons,push,base,Populated]
          obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ez
          simp [d,dx,dy,dz,cob_cons,push,base,Populated]
  apply d_faces
  intro D hD
  exact value_empty [] (mt hD.populated h)

theorem value_closed (ms : List (Mark X Y Z)) (h : degree C = ms.length+4) :
    d (value ms) C = 0 := by
  cases ms with
  | nil => exact base_closed h
  | cons m ms => rw [value,d_d]; rfl

theorem d_const (b : Bit) (f : Form X Y Z) (C : Cell X Y Z) :
    d (fun D => b * f D) C = b * d f C := by
  rcases (by decide : ∀ a : Bit, a=0 ∨ a=1) b with rfl|rfl
  · rw [zero_mul]
    exact d_faces (fun _ _ => zero_mul _)
  simp

def Fixed (m : Mark X Y Z) (C : Cell X Y Z) (b : Bit) :=
  ∀ x ∈ C.1, ∀ y ∈ C.2.1, ∀ z ∈ C.2.2, m.sign x y z = b

theorem Fixed.face {m : Mark X Y Z} {b : Bit} (h : Fixed m C b) (hd : Face D C) :
    Fixed m D b :=
  fun x hx y hy z hz => h x (hd.1.subset hx) y (hd.2.1.subset hy) z (hd.2.2.1.subset hz)

theorem Fixed.eq {m : Mark X Y Z} {b : Bit} (h : Fixed m C b) (hp : Populated C) :
    anchor m C = b := by
  obtain ⟨x,y,z⟩ := C
  cases x <;> cases y <;> cases z <;> simp [Populated] at hp
  exact h _ (by simp) _ (by simp) _ (by simp)

theorem value_zero {ms : List (Mark X Y Z)} {m : Mark X Y Z} {b : Bit}
    (h : Fixed m C b) (hm : m ∈ ms) (hl : degree C = ms.length + 3) :
    value ms C = 0 := by
  induction ms generalizing C with
  | nil => simp at hm
  | cons t ms ih =>
    rw [value]
    rcases List.mem_cons.mp hm with rfl|ht
    · rw [d_congr (g := fun D => b * value ms D) ?_, d_const,
        value_closed ms (by simp only [List.length_cons] at hl; omega),mul_zero]
      intro D hd
      simp only [Pi.mul_apply]
      by_cases hp : Populated D
      · rw [(h.face hd).eq hp]
      rw [value_empty ms hp,mul_zero,mul_zero]
    apply d_faces
    intro D hd
    have hd' := hd.2.2.2
    rw [Pi.mul_apply,ih (h.face hd) ht (by simp only [List.length_cons] at hl; omega),mul_zero]

end TensorFrontiers.TR19.Hopf
