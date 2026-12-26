module

public import TensorFrontiers.TR19.Hopf.Step

/-! Reflection in one factor multiplies the boundary contribution by the corresponding character bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

def bit (b : Bool) : Bit := if b then 1 else 0

variable {X Y Z : Type}

structure Action (X Y Z : Type) where
  u : X → X
  v : Y → Y
  w : Z → Z
  which : Character → Bool

def Action.move (A : Action X Y Z) (C : Cell X Y Z) : Cell X Y Z :=
  (C.1.map A.u,C.2.1.map A.v,C.2.2.map A.w)

theorem Action.pop (A : Action X Y Z) (C : Cell X Y Z) :
    Populated (A.move C) ↔ Populated C := by simp [Populated,move]

variable [Zero X] [Zero Y] [Zero Z]

def Clean (C : Cell X Y Z) : Prop :=
  (∀ x ∈ C.1, x ≠ 0) ∧ (∀ y ∈ C.2.1, y ≠ 0) ∧ (∀ z ∈ C.2.2, z ≠ 0)

theorem Clean.face {C D : Cell X Y Z} (h : Clean C) (hd : Face D C) : Clean D :=
  ⟨fun x hx => h.1 x (hd.1.subset hx),fun y hy => h.2.1 y (hd.2.1.subset hy),
    fun z hz => h.2.2 z (hd.2.2.1.subset hz)⟩

def Law (A : Action X Y Z) (m : Mark X Y Z) : Prop :=
  ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 →
  m.sign x y z + m.sign (A.u x) (A.v y) (A.w z) = bit (A.which m.rule)

variable {C : Cell X Y Z} {A : Action X Y Z}

theorem Law.selector {m : Mark X Y Z} (hm : Law A m) (h : Clean C) (hp : Populated C) :
    anchor m C + anchor m (A.move C) = bit (A.which m.rule) := by
  obtain ⟨x,y,z⟩ := C
  cases x <;> cases y <;> cases z <;> simp [Populated] at hp
  exact hm _ _ _ (h.1 _ List.mem_cons_self) (h.2.1 _ List.mem_cons_self)
    (h.2.2 _ List.mem_cons_self)

theorem reflected_product {m : Mark X Y Z} {ms : List (Mark X Y Z)}
    (hm : Law A m) (h : Clean C) (hv : value ms (A.move C) = value ms C) :
    (anchor m * value ms) C + (anchor m * value ms) (A.move C) =
      bit (A.which m.rule) * value ms C := by
  simp only [Pi.mul_apply,hv,← add_mul]
  by_cases hp : Populated C
  · rw [hm.selector h hp]
  rw [value_empty ms hp,mul_zero,mul_zero]

theorem reflected {ms : List (Mark X Y Z)} (ha : ∀ m ∈ ms, Law A m)
    (h : Clean C) (hl : degree C = ms.length+3) :
    value ms (A.move C) = value ms C := by
  induction ms generalizing C with
  | nil =>
    by_cases hp : Populated C
    · simp [value,base,hp,(A.pop C).mpr hp]
    simp [value,base,hp,mt (A.pop C).mp hp]
  | cons m ms ih =>
    have hd : degree C = ms.length+4 := by simpa [Nat.add_assoc] using hl
    have he : d ((anchor m * value ms) + pull A.u A.v A.w (anchor m * value ms)) C =
        d (fun D => bit (A.which m.rule) * value ms D) C := by
      apply d_congr
      intro D hD
      have hh : degree D = ms.length + 3 := by have := hD.2.2.2; omega
      exact reflected_product (ha m (by simp)) (h.face hD)
        (ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)) (h.face hD) hh)
    rw [d_add,← pull_d,Pi.add_apply,d_const,value_closed ms hd,mul_zero] at he
    change d (anchor m * value ms) C + d (anchor m * value ms) (A.move C) = 0 at he
    rw [value]
    grind

theorem reflected_step {m : Mark X Y Z} {ms : List (Mark X Y Z)}
    (ha : ∀ t ∈ m::ms, Law A t) (h : Clean C) (hl : degree C = ms.length+3) :
    (anchor m * value ms) C + (anchor m * value ms) (A.move C) =
      bit (A.which m.rule) * value ms C :=
  reflected_product (ha m (by simp)) h (reflected (fun t ht => ha t (by simp [ht])) h hl)

end TensorFrontiers.TR19.Hopf
