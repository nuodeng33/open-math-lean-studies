module

public import LogRank.PledgeLabels

/-! An adjacent pair of certificates gives an affine description
on a strip obtained by fixing just the other probes. -/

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

variable [Fintype Y] {T : Chart J r k} {L : J → Y → Bool} {E : Finset Y}

def GoodAt (D : Finset (Finset Y)) (L : J → Y → Bool) (y : Y) :=
  ∀ j z, ∃ A ∈ D, ∀ w ∈ A, L j w = L j y ∧ L z w = L z y

def TrueOn (f : X → Y → Bool) (l : Fin r ↪ X) (T : Chart J r k) (L : J → Y → Bool)
    (E : Finset Y) (g : Y → Bool) :=
  ∀ j y, y ∉ E → T.atWord j (reply f l y) → g y = L j y

omit [Fintype Y] in
theorem agrees_on {S : Finset (Fin r)} {b c : Fin r → Bool} {e : Bool}
    (hm : T.atWord j (Oracle.replace b i e)) (hS : (T.use j).erase i ⊆ S)
    (hb : ∀ x ∈ S, c x = b x) (hc : c i = e) : T.atWord j c := by
  intro x hx
  have hh := hm x hx
  by_cases he : x = i
  · subst x
    simpa [Oracle.replace,hc] using hh
  rw [hb x (hS (mem_erase.mpr ⟨he,hx⟩))]
  simpa [Oracle.replace,he] using hh

theorem strip (hh : TrueOn f l T L E g) (he : n*E.card ≤ Fintype.card Y)
    {S : Finset (Fin r)} (hs : (T.use j).erase i ⊆ S) (hs' : (T.use z).erase i ⊆ S)
    {y : Y} (hy : GoodAt D L y) (hx : T.across i j z) :
    ∃ A ∈ D, ∃ b, Agrees f (l i) (given f l A S b) n (fun w => bit (g w)) (delta L j z y) := by
  obtain ⟨b,hb,hb'⟩ := hx
  obtain ⟨A,ha,hA⟩ := hy j z
  refine ⟨A,ha,b,bit (L j y),?_⟩
  apply le_trans _ he
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨hw₀,hw₁⟩ := mem_filter.mp hw
  obtain ⟨hw₂,hw₃⟩ := mem_filter.mp hw₀
  by_contra hw'
  apply hw₁
  change bit (g w) = delta L j z y*bitMatrix f (l i) w + _
  have hall : ∀ x ∈ S, reply f l w x = b x := hw₃
  cases hc : f (l i) w
  · have hc' : reply f l w i = false := hc
    rw [hh j w hw' (agrees_on hb hs hall hc'),(hA w hw₂).1]
    simp [hc]
  have hc' : reply f l w i = true := hc
  rw [hh z w hw' (agrees_on hb' hs' hall hc'),(hA w hw₂).2]
  simp [delta,hc]

end LogRank.Pledge
