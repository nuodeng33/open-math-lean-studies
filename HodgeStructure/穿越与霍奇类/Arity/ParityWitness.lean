import BinaryCoordinates

namespace BitWindows.Binary

variable {J : Type*}

def low (s : Vec J) : Vec (Option J)
  | none => 0
  | some i => s i

def sides (x : Vec (Option J)) : Vec J := fun i => x (some i)

def pole (J : Type*) : Vec (Option J)
  | none => 1
  | some _ => 0

theorem lowerSum (s t : Vec J) : low (s+t) = low s + low t := by
  funext i
  cases i with
  | none => exact (zero_add _).symm
  | some _ => rfl

theorem decomposition (x : Vec (Option J)) :
    x = low (sides x) ∨ x = low (sides x) + pole J := by
  rcases twoValues (x none) with h | h
  · left
    funext i
    cases i with
    | none => exact h
    | some j => rfl
  · right
    funext i
    cases i with
    | none => exact h.trans (zero_add _).symm
    | some j => exact (add_zero _).symm

theorem horizontal (x : Vec (Option J)) (hx : x ≠ 0) (hy : x ≠ pole J) :
    sides x ≠ 0 := by
  intro hz
  have he : low (sides x) = 0 := by
    rw [hz]
    funext i
    cases i <;> rfl
  rcases decomposition x with eq | eq
  · exact hx (eq.trans he)
  · exact hy (eq.trans (by rw [he,zero_add]))

def fixed (f : Vec (Option J) → ℤ) (t : Vec (Option J)) : Prop :=
  ∀ x, f (x+t) = f x

theorem lowerFixed {f : Vec (Option J) → ℤ} {t : Vec (Option J)}
    (ht : fixed f t) (hp : fixed f (pole J)) :
    ∀ x, f (low (x + sides t)) = f (low x) := by
  intro x
  rw [lowerSum]
  rcases decomposition t with he | he
  · rw [← he,ht]
  · have h := ht (low x)
    conv_lhs at h => rw [he,← add_assoc,hp]
    exact h

variable [Fintype J] [DecidableEq J]

def parity (J : Type*) [Fintype J] [DecidableEq J] : (Vec (Option J) → ℤ) →+ F :=
  AddMonoidHom.mk' (fun f => ∑ s : Vec J, (f (low s) : F)) (by
    intro a b
    simp only [Pi.add_apply,Int.cast_add,Finset.sum_add_distrib])

noncomputable def mark (f : Vec (Option J) → ℤ) : F := by
  classical
  exact if fixed f (pole J) then parity J f else 0

theorem paired {f : Vec (Option J) → ℤ} {t : Vec (Option J)}
    (ht : fixed f t) (hp : fixed f (pole J)) (hv : sides t ≠ 0) : parity J f = 0 := by
  change (∑ s : Vec J, (f (low s) : F)) = 0
  apply Finset.sum_ninvolution (fun s => s + sides t)
  · intro s
    rw [lowerFixed ht hp s,charTwo]
  · intro s _
    exact fun he => hv (add_left_cancel (he.trans (add_zero _).symm))
  · intro s
    exact Finset.mem_univ _
  · intro s
    rw [add_assoc,twice,add_zero]

omit [DecidableEq J] in
theorem slide {l : List (Vec (Option J))} {t : Vec (Option J)}
    (ht : ∀ a ∈ l, dot a t = 0) {f : Vec (Option J) → ℤ}
    (h : (system (Option J)).depends l f) : fixed f t := by
  intro x
  apply h
  intro a ha
  rw [caseBit,caseBit,dotRight,ht a ha,add_zero]

theorem eachWindow (l : List (Vec (Option J))) (hl : l.length ≤ Fintype.card J) :
    ∃ A : (Vec (Option J) → ℤ) →+ F, ∀ f,
      (system (Option J)).depends l f → mark f = A f := by
  classical
  obtain ⟨t,ht,hk⟩ := kernel l (by rw [Fintype.card_option]; omega)
  by_cases he : t = pole J
  · subst t
    refine ⟨parity J,?_⟩
    intro f hf
    unfold mark
    exact ite_eq_left (slide hk hf)
  · refine ⟨0,?_⟩
    intro f hf
    unfold mark
    split
    · rename_i hp
      exact paired (slide hk hf) hp (horizontal t ht he)
    · rfl

end BitWindows.Binary
