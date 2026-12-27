module

public import LogRank.AddressCube

/-! A partial binary word at each point. An unspecified coordinate
cannot be used to realize either bit in the shattering test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Profile

open Finset
variable {X : Type} {m d n : ℕ} {S T : Finset X}
    {P : X → Fin m → Bool → Prop} {i : Fin m} {D : Finset (Fin m)}

def Consistent (P : X → Fin m → Bool → Prop) :=
  ∀ x i b c, P x i b → P x i c → b = c

def Compatible (P : X → Fin m → Bool → Prop) (x y : X) :=
  ∀ i b c, P x i b → P y i c → b = c

def Shattered (P : X → Fin m → Bool → Prop) (S : Finset X) (D : Finset (Fin m)) :=
  ∀ w : Fin m → Bool, ∃ x ∈ S, ∀ i ∈ D, P x i (w i)

open scoped Classical in
def family (P : X → Fin m → Bool → Prop) (S : Finset X) :=
  univ.filter fun D => Shattered P S D

open scoped Classical in
def part (P : X → Fin m → Bool → Prop) (S : Finset X) (i : Fin m) (b : Bool) :=
  S.filter fun x => P x i b

@[simp] theorem mem_family : D ∈ family P S ↔ Shattered P S D := by
  classical
  simp [family]

@[simp] theorem mem_part {b : Bool} {x : X} : x ∈ part P S i b ↔ x ∈ S ∧ P x i b := by
  classical
  simp [part]

theorem part_le (P : X → Fin m → Bool → Prop) (S : Finset X) (i : Fin m) (b : Bool) :
    family P (part P S i b) ⊆ family P S := by
  intro D hd
  apply mem_family.mpr
  intro w
  obtain ⟨x,hx,he⟩ := mem_family.mp hd w
  exact ⟨x,(mem_part.mp hx).1,he⟩

theorem missing (h : Consistent P) {b : Bool}
    (he : D ∈ family P (part P S i b)) : i ∉ D := by
  intro hi
  obtain ⟨x,hx,hu⟩ := mem_family.mp he (fun _ => !b)
  have hb := h _ _ _ _ (mem_part.mp hx).2 (hu i hi)
  cases b <;> contradiction

theorem extend (h₀ : D ∈ family P (part P S i false))
    (h₁ : D ∈ family P (part P S i true)) : insert i D ∈ family P S := by
  apply mem_family.mpr
  intro w
  have ht : D ∈ family P (part P S i (w i)) := by cases w i <;> assumption
  obtain ⟨x,hx,he⟩ := mem_family.mp ht w
  refine ⟨x,(mem_part.mp hx).1,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | hu
  · exact (mem_part.mp hx).2
  exact he _ hu

end LogRank.Profile
