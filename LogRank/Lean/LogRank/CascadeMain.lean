module

public import LogRank.CascadeError
public import LogRank.DualBandPredict

/-! One original restriction has simultaneous interactive and two-space obstructions at the prescribed average error rate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open DualBand

def Hard (f : X → Y → Bool) [Fintype X] [Fintype Y] (a p : ℕ) :=
  (∀ g : X → Y → Bool, detCommComplexity g+2 ≤ p →
    Fintype.card X*Fintype.card Y < 4*a*changes f g) ∧
  ∀ (l d : ℕ), 8*l+3 ≤ p → 3 ≤ d → (4+height (2*a))*(d+1) ≤ l →
    ∀ E : Matrix X Y ℝ, 256*a*nnz E ≤ Fintype.card X*Fintype.card Y →
    ∀ {I : Type} [Fintype I] (b : Y → I) (z : ℕ), Fintype.card I ≤ 2^z → z+3 ≤ 5*l →
    ∃ (u : Fin (d+1) ↪ X) (i : I) (L : (Fin (d+1) → Bool) ↪ Y),
      (∀ w, b (L w) = i) ∧ (∀ w j, E (u j) (L w) = 0 ∧ f (u j) (L w) = w j) ∧
      ∀ g : X → Y → Bool, (∀ x y, E x y = 0 → f x y = g x y) →
        Values (fun y j => g (u j) y) d ∧ Report (Function.swap g) d

variable [Fintype X] [Fintype Y]

theorem hard [Nonempty Y] (h : Limits f p (2*a)) : Hard f a p := by
  refine ⟨fun _ hh => far h hh,?_⟩
  intro l d hl hd hx E he I _ b z hi hz
  rw [show 256*a = 128*(2*a) by ring] at he
  exact DualBand.common h he hl hd hx hz b hi

theorem both (hr : (commMatrix f).rank ≤ r) (ha : 0 < a) (hb : r ≤ a*4^j+1)
    (hd : price r p j < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y),
      Hard (fun i j => f (l i) (e j)) a p ∧ Hard (fun i j => f (l j) (e i)) a p := by
  obtain ⟨I,J,_,_,l,e,_,_,S,T,_,_,_,hS,hT,h₀⟩ := Cascade.persistent hr ha hb hd
  let _ := hS.to_subtype
  let _ := hT.to_subtype
  have hh := h₀ S Subset.rfl T Subset.rfl 0 (by omega) (by simp) (by simp)
  rw [Nat.sub_zero] at hh
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  exact ⟨↥S,↥T,inferInstance,inferInstance,hS.to_subtype,hT.to_subtype,u,v,hard hh.1,hard hh.2⟩

end LogRank.Cascade
