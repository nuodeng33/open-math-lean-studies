module

public import LogRank.OracleQuery

/-! Compare two settings of the queried bit. The two labels they
select need only agree with their declared values on one region. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

def edge (P : (Fin r → Bool) → I) (C : I → Y → Bool) (i : Fin r)
    (b : Fin r → Bool) (y : Y) :=
  bit (C (P (replace b i true)) y) - bit (C (P (replace b i false)) y)

def Good (D : Finset (Finset Y)) (P : (Fin r → Bool) → I) (C : I → Y → Bool) (y : Y) :=
  ∀ b b' : Fin r → Bool, ∃ A ∈ D,
    ∀ z ∈ A, C (P b) z = C (P b) y ∧ C (P b') z = C (P b') y

def answer (f : X → Y → Bool) (l : Fin r ↪ X) (P : (Fin r → Bool) → I)
    (C : I → Y → Bool) (y : Y) := C (P (reply f l y)) y

variable [Fintype Y] {i : Fin r} {b : Fin r → Bool} {y : Y} {S : Finset (Fin r)}

theorem model (hy : Good D P C y)
    (hp : ∀ c, (∀ j ∈ S, c j = b j) → P c = P (replace b i (c i)))
    (he : n*(diff g (answer f l P C)).card ≤ Fintype.card Y) :
    ∃ A ∈ D, Agrees f (l i) (given f l A S b) n (fun z => bit (g z)) (edge P C i b y) := by
  obtain ⟨A,hA,ha⟩ := hy (replace b i false) (replace b i true)
  refine ⟨A,hA,bit (C (P (replace b i false)) y),?_⟩
  apply le_trans _ he
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz',hz''⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz'
  refine mem_filter.mpr ⟨mem_univ _,fun hu => hz'' ?_⟩
  change bit (g z) = edge P C i b y*bitMatrix f (l i) z + _
  have hv := hp (reply f l z) h₂
  rw [hu,answer,hv,edge]
  change bit (C (P (replace b i (f (l i) z))) z) = _
  cases hc : f (l i) z <;> simp [hc,(ha z h₁).1,(ha z h₁).2]

theorem fixed (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r)
    (hp : Short P k) (hg : affine f g)
    (he : n*(diff g (answer f l P C)).card ≤ Fintype.card Y)
    (i : Fin r) (b c : Fin r → Bool) {y z : Y} (hy : Good D P C y) (hz : Good D P C z) :
    edge P C i b y = edge P C i c z := by
  obtain ⟨S,hs,hi,h₁⟩ := pair hp i b
  obtain ⟨T,hu,hj,h₂⟩ := pair hp i c
  obtain ⟨A,hA,ha⟩ := model (i:=i) (b:=b) (S:=S ∪ T) hy
    (fun w hw => h₁ w (fun j h => hw j (mem_union_left _ h))) he
  obtain ⟨B,hB,hb⟩ := model (i:=i) (b:=c) (S:=S ∪ T) hz
    (fun w hw => h₂ w (fun j h => hw j (mem_union_right _ h))) he
  exact slopes hl ht ((card_union_le ..).trans (by omega)) (by simp [hi,hj])
    hA hB hg ha hb

end LogRank.Oracle
