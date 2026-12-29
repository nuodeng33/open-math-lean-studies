module

public import RankCompetition.TR05.JetCircuitCut
public import RankCompetition.TR05.JetCircuitDiagonalRank

/-!
Two strips on the additional singleton, and the rows and columns belonging to the target itself.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable {x : ℕ → A} {y : ℕ → B} {W : Space A B} [Fintype A] [Fintype B]

omit [Fintype A] in
theorem avoid_last (hx : Distinct x (s+1)) : ¬band x s (x s) := by
  rintro ⟨i,hi,he⟩
  exact hi.ne (hx i (by omega) s (by omega) he)

omit [Fintype A] in
theorem band.grow {a : A} (h : band x s a) : band x (s+1) a := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,by omega,he⟩

omit [Fintype A] in
theorem band.last : band x (s+1) (x s) := ⟨s,by omega,rfl⟩

theorem arms (hx : Distinct x (s+1)) (hy : Distinct y (s+1))
    (hd : ∀ i < s, diag x y i ∈ W)
    (he : ∀ j < s+1, unitCell (x s) (y j) ∈ W)
    (hf : ∀ i < s, unitCell (x i) (y s) ∈ W) :
    Stock W (s+1+2*s) (rect x y (s+1) (s+1)) := by
  have h₁ : Stock W (1*(s+1)) (fun a b => a=x s ∧ band y (s+1) b) := by
    have h := rect_rank (k:=1) (x:=fun _ => x s) (fun _ _ _ _ _ => by omega)
      hy (fun _ _ => he)
    exact h.relax (fun _ _ ⟨⟨_,_,h⟩,k⟩ => ⟨h.symm,k⟩)
  have h₂ : Stock W (s*1) (fun a b => band x s a ∧ b=y s) :=
    (rect_rank (l:=1) (y:=fun _ => y s) (hx.down (by omega : s ≤ s+1))
      (fun _ _ _ _ _ => by omega) (fun i hi _ _ => hf i hi)).relax
        (fun _ _ ⟨k,_,_,h⟩ => ⟨k,h.symm⟩)
  have h₀ := diag_stock (hx.down (by omega : s ≤ s+1)) (hy.down (by omega)) hd
  have h₃ := h₀.join h₂ (by rintro _ _ ⟨_,h⟩ ⟨_,rfl⟩;exact avoid_last hy h)
  rw [show s+1+2*s=s+s*1+1*(s+1) by omega]
  refine (h₃.join h₁ ?_).relax ?_
  · rintro _ _ (⟨h,_⟩ | ⟨h,_⟩) ⟨rfl,_⟩ <;> exact avoid_last hx h
  rintro _ _ ((⟨h,k⟩|⟨h,rfl⟩)|⟨rfl,k⟩)
  · exact ⟨h.grow,k.grow⟩
  · exact ⟨h.grow,band.last⟩
  exact ⟨band.last,k⟩

def axes (x : ℕ → A) (y : ℕ → B) (s : ℕ) : Region A B :=
  fun a b => band x s a ∨ band y s b

theorem axes_stock (hx : Distinct x s) (hy : Distinct y s)
    (hm : ∀ i < s, ∀ b, unitCell (x i) b ∈ W)
    (hn : ∀ j < s, ∀ a, unitCell a (y j) ∈ W) :
    Stock W (Fintype.card A*Fintype.card B - (Fintype.card A-s)*(Fintype.card B-s)) (axes x y s) := by
  let P (p : A × B) := axes x y s p.1 p.2
  have e : {p // ¬ P p} ≃ {a // ¬ band x s a} × {b // ¬ band y s b} :=
    ⟨fun p => (⟨p.val.1,fun h => p.property (Or.inl h)⟩,⟨p.val.2,fun h => p.property (Or.inr h)⟩),
      fun p => ⟨(p.1,p.2),fun h => h.elim p.1.property p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  have he := (Fintype.card_congr e).trans (Fintype.card_prod ..)
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_subtype_compl,
    Fintype.card_prod,band_card hx,band_card hy] at he
  rw [← he,Nat.sub_sub_self (Fintype.card_subtype_le P |>.trans_eq (Fintype.card_prod ..))]
  apply cell_rank
  rintro _ _ (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
  · exact hm _ hi _
  exact hn _ hj _

end Circuit

end RankCompetition.TR05.Jet
