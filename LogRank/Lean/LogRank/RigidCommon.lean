module

public import LogRank.RigidCurve
public import LogRank.RigidSplit

/-! The smaller price holds on every row, uniformly under arbitrary further row restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Layers Layers.Split
variable {X Y Z : Type} {r k d n m s L : ℕ} {f : X → Y → Bool}

open Halo

variable [Fintype Y] [Nonempty Y]

theorem common (hd : 1 ≤ d) (n : ℕ) {X : Type} [Fintype X] (f : X → Y → Bool)
    (h : inc f 1 ≤ L.choose 2) (hn : Fintype.card X ≤ n) :
    Layers.complete f d (rate L d) := by
  induction n generalizing X with
  | zero =>
    have : IsEmpty X := Fintype.card_eq_zero_iff.mp (by omega)
    exact Layers.empty _ _ _
  | succ n ih =>
    cases isEmpty_or_nonempty X with
    | inl he => exact Layers.empty _ _ _
    | inr hx =>
      obtain ⟨E,O,hj,hc,hu,he,i,hi⟩ := Layers.support (degree_cover f d)
        (degree_pos f d) (smaller_rate h hd)
      apply stitch hj hc hu he
      let P : X → Prop := fun j => O j j ≤ 0
      have hp : Fintype.card (Subtype P) < Fintype.card X :=
        Fintype.card_lt_of_injective_of_notMem
          (f := (Subtype.val : Subtype P → X)) Subtype.val_injective
          (show i ∉ Set.range (Subtype.val : Subtype P → X) by
            rintro ⟨⟨x,hx⟩,rfl⟩
            exact hi.not_ge hx)
      exact ih (f ∘ (Subtype.val : Subtype P → X))
        ((inc_restrict f 1 _).trans h) (by omega)

variable [Fintype X] [Nonempty X]

def allowance (f : X → Y → Bool) (L d : ℕ) := volume L d + ((Paths.signed f).rank - (L+1))

def full_price (f : X → Y → Bool) (L : ℕ) : Prop :=
  ∀ d, 1 ≤ d → ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
    (T : Y → Matrix (Fin m) (Fin n) ℝ),
      n ≤ allowance f L (d+1) ∧ m ≤ allowance f L d ∧ Reads f z u T (rate L d)

theorem full_of_inc (f : X → Y → Bool) (h : inc f 1 ≤ L.choose 2) :
    full_price f L := by
  intro d hd
  obtain ⟨E,O,hj,he,ho,hl,hp⟩ := common hd _ f h le_rfl
  obtain ⟨V,W,T,hv,hw,hc,ht⟩ := hj.raw
  have hV (i : X) : V i ⬝ᵥ V i ≤ rate L d * O i i := by
    rw [← gram_entry,hv]
    exact hl i
  have hW (i : X) : W i ⬝ᵥ W i = O i i := by rw [← gram_entry,hw]
  have hb (j : ℕ) (hj : 1 ≤ j) : finrank ℝ (degree f j) ≤ allowance f L j := by
    have hh := width_bound f h hj
    unfold allowance
    omega
  exact ⟨_,_,_,_,_,he.trans (hb _ (Nat.succ_pos _)),ho.trans (hb _ hd),
    adjust V W T (fun i => O i i) (rate_pos L d) hV hW hp hc ht⟩

end LogRank.Rigid
