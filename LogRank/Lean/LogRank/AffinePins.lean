module

public import LogRank.ConsistentSymbols

/-! A certificate may name different auxiliary Boolean functions
for every input and every coordinate. Only its length is charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}
variable {u : X → Bool} {c : Bool}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool} {t : ℕ}

def Certified (P : (X → Bool) → Prop) (U : X → Fin m → Bool) (k : ℕ) :=
  ∀ x i, ∃ Z : Fin k → X → Bool, (∀ l, P (Z l)) ∧
    ∀ x', (∀ l, Z l x' = Z l x) → U x' i = U x i

theorem to_pins {P : (X → Bool) → Prop}
    (hs : ∀ u, P u → Simple f u) (hp : Certified P U k) : Pins f U k := by
  classical
  intro x i
  obtain ⟨Z,hz,he⟩ := hp x i
  have ht (l) : ∃ T : Finset Y, T.card ≤ 1 ∧ ∀ x', (∀ j ∈ T, f x' j = f x j) → Z l x' = Z l x := by
    rcases hs (Z l) (hz l) with ⟨b,h⟩|⟨j,e,h⟩
    · exact ⟨∅,by simp,fun x' _ => (h x').trans (h x).symm⟩
    exact ⟨{j},(card_singleton _).le,fun x' hh =>
      (h x').trans ((congrArg e (hh j (mem_singleton_self _))).trans (h x).symm)⟩
  choose T hc hv using ht
  refine ⟨univ.biUnion T,?_,fun x' h => he x' (fun l => hv l x'
    (fun j hj => h j (mem_biUnion.mpr ⟨l,mem_univ _,hj⟩)))⟩
  simpa using card_biUnion_le_card_mul univ T 1 fun i _ => hc i

def Rigid (f : X → Y → Bool) := ∀ u, Preserves f u → Simple f u

variable [Fintype Y] [Fintype X]

def AffineRestricted (f : X → Y → Bool) (b : Bool) (h : ℕ) :=
  ∃ m ≤ 2^h, ∃ (U : X → Fin m → Bool) (V : Y → Fin m → Bool),
    Guards f b (together f b U V) ∧ Certified (NearAffine f) U h ∧ Dim (together f b U V) h

theorem Rigid.restrict (hr : Rigid f) (h : AffineRestricted f b k) :
    Restricted f b k := by
  obtain ⟨m,hm,U,V,hg,hp,hd⟩ := h
  exact ⟨m,hm,U,V,hg,to_pins (fun u hu => hr u hu.preserves) hp,hd⟩

end LogRank.Literals
