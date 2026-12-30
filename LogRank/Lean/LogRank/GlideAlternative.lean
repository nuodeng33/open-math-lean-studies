module

public import LogRank.GlideList

/-! A rank-only alternative with arbitrary real score spaces and local
gross errors. The list of other possible answers precedes the row basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

variable [Fintype X] [Fintype Y]

def certifies (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (l : Fin t → X) :=
  ∀ g, affine f g → ∀ v ∈ W, ∀ c : (Fin t → Bool) → ℝ, AffineWords c →
    ∀ δ : ℝ, δ < 1/4 → Near f l v c g δ →
    (g ∈ listFor f W ∧ ∀ p q, c q-c p ≤ 1/2) ∨ ReadsOne f l g

def rigid (f : X → Y → Bool) (k : ℕ) :=
  let r := (bitMatrix f).rank
  64+46*k ≤ r ∧ ∀ (I : Type) [Fintype I], Fintype.card I ≤ r^k →
    ∀ U : I → Submodule ℝ (Y → ℝ), (∀ i, finrank ℝ (U i) ≤ k+1) → (∀ i, 1 ∈ U i) →
    (∀ i, (listFor f (U i)).card ≤ r^(20*(k+1))) ∧
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin k ↪ Fin r, ∀ i, certifies f (U i) (l ∘ e)

theorem from_stable (hc : Stable f 1 (64+46*k)) (hr : 2 ≤ (bitMatrix f).rank) :
    rigid f k := by
  have hh := stable_size hc hr
  refine ⟨hh,?_⟩
  intro I _ hi U hw h₁
  obtain ⟨l,hl,he⟩ := Glide.choose (t:=k) hc (by omega) (by omega) (by omega) (by omega)
    hi U hw (by omega)
  refine ⟨fun i => count hc (by omega) (by omega) (by omega) (by omega) (hw i), l,hl,?_⟩
  intro e i g hg v hv c ha δ hd hn
  by_cases hs : ∀ p q, c q-c p ≤ 1/2
  · exact .inl ⟨mem_filter.mpr ⟨mem_univ _,hg,small (h₁ i) hv hd hn hs⟩,hs⟩
  push Not at hs
  obtain ⟨p,q,hq⟩ := hs
  exact .inr (large hc (by omega) (by omega) (he e i) (h₁ i) hv hd hg ha hn hq)

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (k : ℕ) :
    detCommComplexity f ≤ cutoff r (192+138*k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ rigid g k ∧ rigid (Function.swap g) k := by
  by_cases hd : detCommComplexity f ≤ cutoff r (192+138*k)
  · exact .inl hd
  rw [show 192+138*k = (64+46*k)*(2*1+1) by omega] at hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀⟩ := Braid.select (d:=1) (a:=64+46*k) hr (lt_of_not_ge hd)
  exact .inr ⟨I,J,iI,iJ,l,e,(rank_pullInputs f l e).trans hr,from_stable h h₀,
    from_stable h.swap (by rwa [swap_rank])⟩

end LogRank.Glide
