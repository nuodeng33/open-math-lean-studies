module

public import Pools.Reference

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

variable {A Ω S : Type} {d n r start stop f slots i j k m u v : ℕ}
  {g fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {x : A → ℕ} {p b w c C : ℝ}

lemma Sparse.relax [Fintype Ω] [Fintype S] {Y : S → ℕ} {X : Ω → A → ℕ}
    (h : Sparse n w c Y X) (pos : 0 ≤ c) (le : c ≤ C) (less : m ≤ n) :
    Sparse m w C Y X := by
  intro I _ _ ar e inj φ B test
  exact (h _ (ar.trans less) _ inj _ _ test).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos le _) test.positive)

def Viable (states : ℕ → Finset ℕ → Prop) (x : A → ℕ)
    (d i m u : ℕ) (w c : ℝ) : Prop :=
  ∃ (Ω S : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (_ : Fintype S) (_ : Nonempty S)
    (X : Ω → Fin m → ℕ) (Y : S → ℕ),
    Stage states i X ∧ Reference x d Y ∧ Sparse u w c Y X

lemma Timeline.first [Fintype A] [Nonempty A]
    (h : Timeline fees start stop f slots g) (game : Branches n r fees initial states)
    (end' : stop ≤ n) (le : m ≤ slots) (room : Room false m f p b)
    (src : ∀ a, x a ∈ initial start) (cap : ∀ a, atom x a ≤ p) (u : ℕ) (w : ℝ) :
    Viable states x 1 (g m) m u w b := by
  have goes := (h.upper 0).trans end'
  obtain ⟨D,sub,hit⟩ := game.extend _ _ h.lower goes _ (game.original _ (h.lower.trans goes))
  have ready : Ready states (g 0) x := ⟨D,hit,fun a => sub (src a)⟩
  obtain ⟨T,_,_,Z,lay,done⟩ :=
    h.block (X := fun _ : Unit => x) game end' (by omega : 0+m ≤ slots)
      room (fun _ => cap) (fun _ => ready)
  rw [Nat.zero_add] at done
  exact ⟨T,Bool → A,inferInstance,inferInstance,inferInstance,inferInstance,Z,doubled x,
    done,(Reference.zero x).double,base x lay u w (zero_le_one.trans room.cost)⟩

lemma Timeline.next (h : Timeline fees start stop f slots g)
    (game : Branches n r fees initial states) (end' : stop ≤ n)
    (old : Viable states x d (g i) m u w c) (live : 0 < m)
    (le : i+j ≤ slots) (room : Room false j f (1/(m:ℝ)) b)
    (cw : 1 ≤ c) (ww : 1 ≤ w) (arity : 2*v ≤ u)
    (loss : b*c^2*overhead w v m^2 ≤ C) :
    Viable states x (d+1) (g (i+j)) j v w C := by
  have : NeZero m := ⟨live.ne'⟩
  obtain ⟨Ω,S,_,_,_,_,X,Y,stage,ref,thin⟩ := old
  have cap : ∀ ω a, atom (X ω) a ≤ 1/(m:ℝ) := by simpa using stage.cap
  obtain ⟨T,_,_,Z,lay,done⟩ := h.block game end' le room cap (fun ω => (stage ω).2)
  have pos := zero_le_one.trans room.cost
  have old' := thin.next lay cw ww pos arity
  rw [Fintype.card_fin] at old'
  exact ⟨T,Bool → S,inferInstance,inferInstance,inferInstance,inferInstance,Z,doubled Y,
    done,ref.double,old'.relax (by positivity) loss le_rfl⟩

end
end MultiplicationBudget.Pools
