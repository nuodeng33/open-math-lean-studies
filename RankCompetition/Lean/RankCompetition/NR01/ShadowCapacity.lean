module

public import RankCompetition.NR01.ShadowLosses

/-!
# Projected star counts within four of a cap
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

structure Capacity (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) (d n : ℕ) : Prop where
  dim : finrank ℝ W = d
  pairs : PairCover W b
  escape : Escape W b d
  shift : ∃ c, Preserves W b c ∧ Generic W c ∧ (∀ i, 0 < c i) ∧
    Fintype.card (Points W c) ≤ n+4 ∧ PairCover W c ∧
    (n+4 ≤ Fintype.card (Points W c) → num W c 3 = r.choose 3)

theorem capacity_of_generic (hb : ∀ i, 0 < b i) (hd : finrank ℝ W = d)
    (hv : n ≤ Fintype.card (Points W b))
    (h : ∀ c, Generic W c → n ≤ Fintype.card (Points W c) →
      Fintype.card (Points W c) ≤ n+4 ∧ PairCover W c ∧
      (n+4 ≤ Fintype.card (Points W c) → num W c 3 = r.choose 3))
    (he : ∀ c, Generic W c → n ≤ Fintype.card (Points W c) →
      PairCover W c → Escape W c d) : Capacity W b d n := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨g,_⟩ := hp.embedding hc hpos
  have hle := hv.trans (Fintype.card_le_of_embedding g)
  obtain ⟨hmax,hpair,htr⟩ := h c hc hle
  refine ⟨hd,?_,?_,c,hp,hc,hpos,hmax,hpair,htr⟩
  · intro S hs
    obtain ⟨y,hy⟩ := hpair S hs
    obtain ⟨z,hz⟩ := hp.specialize hc y.property
    exact ⟨z,hy.trans hz⟩
  intro U T hu ht hcard
  obtain ⟨j,hj,y,hy⟩ := he c hc hle hpair U T hu ht hcard
  obtain ⟨z,hz⟩ := hp.specialize hc y.property
  exact ⟨j,hj,z,hy.trans hz⟩

structure Supply (F : Perimeter n r d) (z : ℕ) where
  Z : Finset (Fin n)
  X : Finset (Fin n)
  E : Finset (Fin n)
  count : Z.card = z
  few : z ≤ 1
  weak : X.card ≤ d*(4-3*z)
  strong : E.card ≤ d*(4+z)
  regular : ∀ i ∉ Z, F.regular i
  ready : ∀ i ∉ X, i ∉ Z → F.ready i
  isolated : ∀ i ∉ E, i ∉ Z → F.ready i ∧ F.Strong i

theorem Capacity.supply (h : Capacity W b d n) (hr : 3 ≤ r) (hW : NoRay W)
    (F : Perimeter n r d) (e : Fin n ↪ Points W b) (he : ∀ i, F.H i = (e i).val) :
    Nonempty (Supply F (irregular e).card) := by
  obtain ⟨c,hp,hc,hpos,hm,hpair,htr⟩ := h.shift
  obtain ⟨g,hg⟩ := hp.embedding hc hpos
  obtain ⟨hf,hx,hs⟩ := unseen_pair hp hc hpos hm hpair htr hr e
  have reg (i : Fin n) (hi : i ∉ irregular e) : F.regular i := by
    change (active (F.H i)).card = d
    rw [he,(regular_of_mem hi).card,h.dim]
  have rd (R : Finset (Fin n)) (i : Fin n) (hl : i ∉ losses g e R)
      (hi : i ∉ irregular e) : F.ready i := by
    refine ⟨reg i hi,?_⟩
    intro k hk
    unfold Perimeter.A at hk ⊢
    rw [he] at hk
    obtain ⟨j,_,hj⟩ := pivot_through hc hW hg hl hi k hk
    exact ⟨j,by rw [he,he];exact hj⟩
  refine ⟨⟨irregular e,losses g e univ,losses g e (irregular e)ᶜ,rfl,hf,
    (losses_count hc hW h.dim _ _ _).trans (Nat.mul_le_mul_left _ hx),
    (losses_count hc hW h.dim _ _ _).trans (Nat.mul_le_mul_left _ hs),
    reg,rd _,?_⟩⟩
  intro i hl hi
  refine ⟨rd _ _ hl hi,?_⟩
  intro k hk j hj
  unfold Perimeter.A at hk hj
  rw [he] at hk
  rw [he,he] at hj
  by_cases hj' : k ∈ active (e j).val
  · have eq : e i = e j := by
      apply Subtype.ext
      apply (e i).property.unique (e j).property.1.1
      intro s hs'
      by_cases hsk : s=k
      · exact hsk.symm ▸ hj'
      exact hj (mem_erase.mpr ⟨hsk,hs'⟩)
    exact reg j (e.injective eq ▸ hi)
  obtain ⟨l,hl',h₁,h₂⟩ := pivot_through hc hW hg hl hi k hk
  have eq : e j = e l := same_ray hk hj' h₁
    (fun _ h₃ h₄ => hj (mem_erase.mpr ⟨h₄,h₃⟩))
    (fun _ h₃ h₄ => h₂ (mem_erase.mpr ⟨h₄,h₃⟩))
  exact reg j ((e.injective eq).symm ▸ mem_compl.mp hl')

end RankCompetition.NR01.Odd.Cubic
