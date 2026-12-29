module

public import LogRank.BoardTraffic

/-! One call to a chosen difference protocol with a short label and one local answer bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


theorem reply (f : X → Y → Bool) {M : A → B → Bool} (hc : Computes M c)
    [Fintype I] (hi : Fintype.card I ≤ 2^h)
    (l : I → X → A) (a : I → X → Bool)
    (hk : ∀ y, ∃ i z, ∀ x, (M (l i x) z ^^ a i x) = f x y) :
    Computes f (h+(c+1)) := by
  cases isEmpty_or_nonempty Y with
  | inl he => exact ⟨.leaf false,funext fun x => funext fun y => isEmptyElim y,Nat.zero_le _⟩
  | inr hy =>
    choose msg u hu using hk
    have : Nonempty I := Nonempty.map msg hy
    have ht (i : I) : Computes (fun x (_ : Y) => a i x) 1 :=
      ⟨.sendLeft (a i) .leaf,rfl,le_rfl⟩
    have he (i : I) := Periods.difference (hc.pullInputs (l i) u) (ht i)
    unfold Computes at he
    choose P hp hd using he
    obtain ⟨P',hx,hy'⟩ := sendRight hi msg P hd
    refine ⟨P',?_,hx⟩
    funext x y
    rw [hy',hp]
    exact hu y x

def labelBits (s a : ℕ) := height s+2+(3*a+1)
def bill (s a c : ℕ) := labelBits s a+(c+1)


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

abbrev Msg (x₀ : X) (g : Row s X → B → Bool) :=
  (Fin s × Fin 4) × Set.range (label x₀ g) × Bool

theorem labels [Fintype B] (x₀ : X) (hr : Fintype.card (Set.range (label x₀ g)) ≤ 5^a) :
    Fintype.card (Msg x₀ g) ≤ 2^labelBits s a := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin,labelBits,pow_add,pow_add 2 (height s),
    pow_add 2 (3*a),pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (lt_two_height _).le le_rfl)
    (Nat.mul_le_mul (hr.trans (Nat.pow_le_pow_left (by decide) _)) le_rfl)

end LogRank.Switchboard
