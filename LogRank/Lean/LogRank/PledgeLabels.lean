module

public import LogRank.PledgeBridge

/-! A common label on good columns, or one coordinate and one
polarity on every certificate. The labels may have arbitrary values elsewhere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable {T : Chart J r k} {L : J → Y → Bool} {H : Y → Prop}

def delta (L : J → Y → Bool) (j z : J) (y : Y) := bit (L z y)-bit (L j y)

def Matched (T : Chart J r k) (L : J → Y → Bool) (H : Y → Prop) :=
  ∀ i j z j' z' y y', T.across i j z → T.across i j' z' → H y → H y' →
    delta L j z y = delta L j' z' y'

theorem binary_edge {y : Y} :
    (delta L j z y = 1 → L j y = false ∧ L z y = true) ∧
    (delta L j z y = -1 → L j y = true ∧ L z y = false) := by
  unfold delta
  cases L j y <;> cases L z y <;> norm_num [bit]

theorem classification (hr : 2*k < r) (hm : Matched T L H) :
    (∀ j z y, H y → L j y = L z y) ∨
      ∃ i, (∀ j y, H y → L j y = T.pts j i) ∨
        ∀ j y, H y → L j y = !(T.pts j i) := by
  by_cases he : ∀ i j z y, T.across i j z → H y → L j y = L z y
  · exact .inl fun j z y hy => T.connected hr (fun a => L a y)
      (fun i a b hab => he i a b y hab hy) j z
  push Not at he
  obtain ⟨i,x,w,u,hx,hu,hne⟩ := he
  have ht : delta L x w u = 1 ∨ delta L x w u = -1 := by
    unfold delta
    generalize L x u = b at hne ⊢
    generalize L w u = c at hne ⊢
    cases b <;> cases c <;> norm_num [bit] at *
  refine .inr ⟨i,?_⟩
  rcases ht with ht|ht
  · refine .inl fun j y hy => ?_
    rcases T.sides i j with ⟨hj,z,hz⟩|⟨hj,z,hz⟩
    · exact ((binary_edge (L:=L) (j:=j) (z:=z) (y:=y)).1
        ((hm _ _ _ _ _ _ _ hz hx hy hu).trans ht)).1.trans hj.symm
    exact ((binary_edge (L:=L) (j:=z) (z:=j) (y:=y)).1
      ((hm _ _ _ _ _ _ _ hz hx hy hu).trans ht)).2.trans hj.symm
  refine .inr fun j y hy => ?_
  rcases T.sides i j with ⟨hj,z,hz⟩|⟨hj,z,hz⟩
  · rw [hj]
    exact ((binary_edge (L:=L) (j:=j) (z:=z) (y:=y)).2
      ((hm _ _ _ _ _ _ _ hz hx hy hu).trans ht)).1
  rw [hj]
  exact ((binary_edge (L:=L) (j:=z) (z:=j) (y:=y)).2
    ((hm _ _ _ _ _ _ _ hz hx hy hu).trans ht)).2

end LogRank.Pledge
