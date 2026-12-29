module

public import RankCompetition.TR05.JetCircuitRobust

/-!
Counting independent directions whose supports are disjoint on a matrix grid.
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

abbrev Grid (A B : Type) := A × B → ℝ
abbrev Space (A B : Type) := Submodule ℝ (Grid A B)
abbrev Region (A B : Type) := A → B → Prop

def Below (S : Space A B) (R : Region A B) : Prop :=
  ∀ f ∈ S, ∀ a b, ¬ R a b → f (a,b) = 0

def Stock (W : Space A B) (k : ℕ) (R : Region A B) : Prop :=
  ∃ S : Space A B, S ≤ W ∧ finrank ℝ S = k ∧ Below S R

variable {W : Space A B} {R P : Region A B} {k l : ℕ}

theorem Stock.zero (W : Space A B) (R : Region A B) : Stock W 0 R := by
  refine ⟨⊥,bot_le,finrank_bot ..,?_⟩
  intro f hf
  change f = 0 at hf
  rw [hf]
  exact fun _ _ _ => rfl

theorem Stock.relax (h : Stock W k R) (u : ∀ a b, R a b → P a b) : Stock W k P := by
  obtain ⟨S,h₁,h₂,h₃⟩ := h
  exact ⟨S,h₁,h₂,fun f hf a b hn => h₃ f hf a b (fun e => hn (u a b e))⟩

variable [Fintype A] [Fintype B]

theorem Stock.rank (h : Stock W k R) : k ≤ finrank ℝ W := by
  obtain ⟨S,h₁,h₂,_⟩ := h
  exact h₂.ge.trans (Submodule.finrank_mono h₁)

theorem Stock.join (h : Stock W k R) (g : Stock W l P) (hu : ∀ a b, R a b → P a b → False) :
    Stock W (k+l) (fun a b => R a b ∨ P a b) := by
  obtain ⟨S,h₁,h₂,h₃⟩ := h
  obtain ⟨T,g₁,g₂,g₃⟩ := g
  have hd : S ⊓ T = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    funext ⟨a,b⟩
    by_cases hr : R a b
    · exact g₃ f hf.2 a b (hu a b hr)
    exact h₃ f hf.1 a b hr
  refine ⟨S ⊔ T,sup_le h₁ g₁,?_,?_⟩
  · have h' := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hd,finrank_bot,add_zero,h₂,g₂] at h'
    exact h'
  intro f hf a b hn
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  rw [Pi.add_apply,h₃ _ hx a b (fun e => hn (Or.inl e)),
    g₃ _ hy a b (fun e => hn (Or.inr e)),add_zero]

def unitCell (a : A) (b : B) : Grid A B := Pi.single (a,b) 1

theorem cell_rank (R : Region A B) (h : ∀ a b, R a b → unitCell a b ∈ W) :
    Stock W (Fintype.card {p : A × B // R p.1 p.2}) R := by
  let f (p : {p : A × B // R p.1 p.2}) := unitCell p.val.1 p.val.2
  have hi : LinearIndependent ℝ f := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro c c' he
    have read (c : {p : A × B // R p.1 p.2} → ℝ) (p) : Fintype.linearCombination ℝ f c p.val = c p := by
      unfold Grid at *
      rw [Fintype.linearCombination_apply,Finset.sum_apply,sum_eq_single_of_mem p (mem_univ p)]
      · simp [f,unitCell]
      intro j _ hj
      simp [f,unitCell,Ne.symm (Subtype.val_injective.ne hj)]
    exact funext fun p => (read _ p).symm.trans ((congrFun he p.val).trans (read _ p))
  refine ⟨Submodule.span ℝ (Set.range f),Submodule.span_le.mpr ?_,
    finrank_span_eq_card hi,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h _ _ p.property
  intro g hg a b hn
  let v := LinearMap.proj (R:=ℝ) (φ:=fun _ : A × B => ℝ) (a,b)
  have hv : Submodule.span ℝ (Set.range f) ≤ v.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    have he : (a,b) ≠ p.val := fun e => hn (by have h' := p.property;rw [← e] at h';exact h')
    exact Pi.single_eq_of_ne he _
  exact hv hg

end Circuit

end RankCompetition.TR05.Jet
