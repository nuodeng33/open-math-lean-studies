module

public import LogRank.ProfileSum

/-! Recursively record one minority coordinate. Points avoiding
all minority sides already agree wherever both specify a bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Profile

open Finset
variable {X : Type} {m d n : ℕ} {S T : Finset X}
    {P : X → Fin m → Bool → Prop} {i : Fin m} {D : Finset (Fin m)}

def branch (P : X → Fin m → Bool → Prop) (v : Fin m → Bool) (x : X)
    (a : Option (Fin m)) : Prop :=
  match a with
  | none => ∀ i, ¬ P x i (v i)
  | some i => P x i (v i)

theorem find_branch (P : X → Fin m → Bool → Prop) (v : Fin m → Bool) (x : X) :
    ∃ a, branch P v x a := by
  by_cases hx : ∃ i, P x i (v i)
  · obtain ⟨i,h⟩ := hx
    exact ⟨some i,h⟩
  exact ⟨none,not_exists.mp hx⟩

abbrev Code (m n : ℕ) := Fin n → Option (Fin m)

theorem color (h : Consistent P) (hn : (family P S).card < 2^n) :
    ∃ p : X → Code m n, ∀ x ∈ S, ∀ y ∈ S, p x = p y → Compatible P x y := by
  induction n generalizing S with
  | zero =>
    refine ⟨fun _ => Fin.elim0,fun x hx => ?_⟩
    have he : ∅ ∈ family P S :=
      mem_family.mpr fun _ => ⟨x,hx,fun _ hu => False.elim (notMem_empty _ hu)⟩
    have hp := card_pos.mpr (show (family P S).Nonempty from ⟨_,he⟩)
    omega
  | succ n ih =>
    choose v hv using choose_side h S
    have ht i : (family P (part P S i (v i))).card < 2^n := by
      have := hv i
      rw [pow_succ] at hn
      omega
    choose p hp using fun i => ih (ht i)
    choose b hb using find_branch P v
    let next (x : X) (a : Option (Fin m)) : Code m n :=
      match a with
      | none => fun _ => none
      | some i => p i x
    refine ⟨fun x => Fin.cons (b x) (next x (b x)),fun x hx y hy he => ?_⟩
    have he₁ : b x = b y := by simpa using congrFun he 0
    have he₂ : next x (b x) = next y (b y) := by
      funext j
      simpa using congrFun he j.succ
    have hbx := hb x
    have hby := hb y
    rw [← he₁] at he₂ hby
    generalize b x = a at hbx hby he₂
    cases a with
    | none => exact same_side v hbx hby
    | some i => exact hp i _ (mem_part.mpr ⟨hx,hbx⟩) _ (mem_part.mpr ⟨hy,hby⟩) he₂

theorem code_size (m n : ℕ) : Fintype.card (Code m n) = (m+1)^n := by
  simp [Code]

end LogRank.Profile
