module

public import LogRank.FibreUseful

/-! One public difference and one bit from the column side recover an entire selected row strip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {t : B → B} {j : Fin s} {i b : Fin q} {K : Type}
  {x₀ : X} {l : Z → X} {P : Plan (fun u z => g (j,u) z) a}

def Located (e : Query s q Y → B) (t : B → B)
    (P : Plan (fun u z => g (j,u) z) a) (i b : Fin q) (y : Y) :=
  ∃ w : Fin s → Fin q, w j = i ∧ P.extra (t (e (w,y))) = b

theorem one_call (he : Includes f g e) (hc : Computes (Translates.change t g) c)
    {U : Finset Z} {v : Bits (4*a)}
    (hi : i ∉ P.still b) (hs : ∀ x ∈ U, Projects (P.palette x₀ l b) i v x)
    (y : K → Y) (hh : ∀ k, Located e t P i b (y k)) :
    Computes (fun (x : U) k => f (l x.val) (y k)) (c+1) := by
  cases isEmpty_or_nonempty ↥U with
  | inl h => exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  | inr h =>
    obtain ⟨u⟩ := h
    have hr (x : U) : ∃ p, p i = x.val ∧ P.palette x₀ l b p = v := hs x x.property
    choose p hp hv using hr
    unfold Located at hh
    choose w hw hb using hh
    let z k := e (w k,y k)
    let row (x : U) : Input s q X := (j,P.fill x₀ l b (p x))
    let bit k := g (row u) (t (z k))
    have ht : Computes (fun (_ : U) k => bit k) 1 := ⟨.sendRight bit .leaf,rfl,le_rfl⟩
    have hd := Periods.difference (hc.pullInputs row z) ht
    have ha (x : U) (k) : g (row x) (z k) = f (l x.val) (y k) := by
      rw [he (row x) (w k,y k)]
      change f (P.fill x₀ l b (p x) (w k j)) (y k) = _
      rw [hw k,Plan.entry hi (hp x)]
    have hx (x : U) k : g (row x) (t (z k)) = bit k :=
      P.read _ (hb k) ((hv x).trans (hv u).symm)
    have heq : (fun x k => Translates.change t g (row x) (z k) ^^ bit k) =
        (fun (x : U) k => f (l x.val) (y k)) := by
      funext x k
      simp [Translates.change,ha,hx]
    rw [← heq]
    exact hd

end LogRank.Fibre
