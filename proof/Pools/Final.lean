module

public import Pools.Viable

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

variable {A Ω S : Type} {d n r start stop f slots i j k m u v : ℕ}
  {g fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {x : A → ℕ} {a b w c C : ℝ}

def Compared [Fintype Ω] [Fintype S] (u : ℕ) (w c : ℝ) (Y : S → ℕ)
    (X : Ω → Fin m → ℕ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], 4*Fintype.card I ≤ u →
    ∀ e : I → Fin m, Function.Injective e →
      ∀ (φ : (I → ℕ) → ℝ) (B : ℝ), (∀ z, 0 ≤ φ z) →
        Resilient Y (fun z : (I × Bool) × Bool → ℕ => φ (pairs (pairs z))) B w →
        (𝔼 ω, φ (X ω ∘ e)) ≤ c^Fintype.card I * B

lemma Stage.extend {X : Ω → A → ℕ} (old : Stage states i X)
    (game : Branches n r fees initial states) (le : i ≤ j) (end' : j ≤ n) :
    Stage states j X := by
  intro ω
  obtain ⟨inj,D,hit,inside⟩ := old ω
  obtain ⟨E,inc,here⟩ := game.extend i j le end' D hit
  exact ⟨inj,E,here,fun a => inc (inside a)⟩

theorem Timeline.finish (h : Timeline fees start stop f slots g)
    (game : Branches n r fees initial states) (end' : stop ≤ n)
    (old : Viable states x d (g i) m u w c) (lm : 0 < m) (lj : 0 < j)
    (le : i+j+k ≤ slots) (first : Room true j f (1/(m:ℝ)) a)
    (second : Room true k f (1/(j:ℝ)) b)
    (cw : 1 ≤ c) (loss : b*a^2*c^4 ≤ C) :
    ∃ (Ω S : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (_ : Fintype S) (_ : Nonempty S)
      (X : Ω → Fin k → ℕ) (Y : S → ℕ),
      Stage states stop X ∧ Reference x d Y ∧ Compared u w C Y X := by
  have : NeZero m := ⟨lm.ne'⟩
  have : NeZero j := ⟨lj.ne'⟩
  obtain ⟨Ω,S,_,_,_,_,X,Y,stage,ref,thin⟩ := old
  have cap : ∀ ω y, atom (X ω) y ≤ 1/(m:ℝ) := by simpa using stage.cap
  obtain ⟨T,_,_,Z,lay,done⟩ := h.block game end' (by omega : i+j ≤ slots)
    first cap (fun ω => (stage ω).2)
  have fresh : ∀ ω y, atom (Z ω) y ≤ 1/(j:ℝ) := by simpa using done.cap
  obtain ⟨R,_,_,L,last,top⟩ := h.block game end' le second fresh (fun ω => (done ω).2)
  refine ⟨R,S,inferInstance,inferInstance,inferInstance,inferInstance,L,Y,
    top.extend game (h.upper _) end',ref,?_⟩
  intro I _ _ arity e inj φ B pos test
  have ap := zero_le_one.trans first.cost
  have bp := zero_le_one.trans second.cost
  exact (thin.finish lay last (zero_le_one.trans cw) ap bp arity e inj φ pos test).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) loss _) test.positive)

end
end MultiplicationBudget.Pools
