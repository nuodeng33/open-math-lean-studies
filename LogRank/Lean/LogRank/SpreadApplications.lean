module

public import LogRank.SpreadExpand

/-! Adding columns with controlled sign rank and few derivative columns characterizes independent labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

variable {f : X → Y → Bool} {n : ℕ}

def Completed (f : X → Y → Bool) (n : ℕ) :=
  ∃ (Z I : Type) (_ : Fintype Z) (_ : Fintype I)
    (g : X → Z → Bool) (j : Y → Z) (T : I → Z → Z) (ρ : Law I) (μ : Law Z),
      (∀ x y, g x (j y) = f x y) ∧ (Paths.signed g).rank ≤ n ∧
      Resets ρ μ T ∧ E ρ (fun i => ((options T (word g) i).card:ℝ)) ≤ n

omit [Fintype Y] in
theorem Divided.expand [Nonempty X] [Nonempty Y] (h : Divided f n) : Completed f n := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩ := h
  have hp : Nonempty P := (inferInstance : Nonempty X).map p
  have hq : Nonempty Q := (inferInstance : Nonempty Y).map q
  let Z := Q × Word P
  let j (y : Y) : Z := (q y,fun i => v i y)
  refine ⟨Z,Z,inferInstance,inferInstance,extendedBit p u,j,rebase,equip Z,equip Z,?_,?_,
    uniform_resets (uniform_rebase P Q),?_⟩
  · intro x y
    apply Translates.value_injective
    change word (extendedBit p u) (j y) x = _
    rw [extended_word]
    exact (he x y).symm
  · rw [← width_labels,labels,extended_word]
    exact (envelope_width p u).trans hc
  have hq' : Fintype.card Q ≤ n := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hc
  conv_rhs => rw [← E_const (equip Z) (n:ℝ)]
  exact E_le fun i _ => by exact_mod_cast (rebase_count p u i).trans hq'

omit [Fintype X] [Fintype Y] [Fintype A] in
theorem Divided.restrict {g : X → A → Bool} (h : Divided g n) (j : Y → A)
    (he : ∀ x y, g x (j y) = f x y) : Divided f n := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,hg⟩ := h
  refine ⟨P,Q,iP,iQ,p,q ∘ j,u,fun i y => v i (j y),hc,?_⟩
  intro x y
  rw [word,← he]
  exact hg _ _

omit [Fintype Y] in
theorem Completed.split (h : Completed f n) (hn : 0 < n) : Divided f (n^516) := by
  obtain ⟨Z,J,iZ,iJ,g,j,T,ρ,μ,he,hr,ht,hc⟩ := h
  have hu := (transfer ht g hn hc).restrict j he
  apply hu.mono
  rw [pow_succ' n 515]
  exact Nat.mul_le_mul_right _ hr

theorem characterization [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {n : ℕ} (hn : 0 < n) :
    (Divided f n → Extended f n ∧ Completed f n) ∧
    (Extended f n ∨ Completed f n → Divided f (n^516)) :=
  ⟨fun h => ⟨h.enlarge,h.expand⟩,Or.rec (fun h => h.split) (fun h => h.split hn)⟩

end LogRank.Spread
