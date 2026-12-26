module

public import RankCompetition.NR01.TransferPencil

/-! At odd polygon orders at most seven of nine independent ternary
positions are visible. Eight would give two complete rows and two
complete columns, forcing both pairs of opposite chord products to agree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Gon

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {S : Finset (Fin n)}

lemma Masks.two_rows (hm : Masks u v A) (hn : 3 ≤ n) (ho : _root_.Odd n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {p q : Fin 3 → Fin n} (hp : Function.Injective p) (hq : Function.Injective q)
    (hs : ∀ i j, p i ≠ q j) {T : Finset (Fin r)} {a b : Fin r} {f : Fin 3 → Fin r}
    (hx : ∀ j, A (p j) = T \ {a,f j}) (hy : ∀ j, A (q j) = T \ {b,f j})
    (i j : Fin 3) : root (p i) * root (q i) = root (p j) * root (q j) := by
  apply hm.pencil_keys hn ho he hp hq hs (a := b) (b := f 0) _ i j
  constructor
  · intro h
    apply hs 0 0
    apply hm.inj hn he
    rw [hx,hy,h]
    intro k hk
    obtain ⟨hk,he⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton] at he
    simp [hk,show k ≠ f 0 from fun e => he (.inr e)]
  intro l
  rw [hx,hy,hx,hy]
  refine ⟨?_,omit_swap _ _ _ _,?_⟩
  · rw [pair_comm a,pair_comm b]
    exact omit_swap _ _ _ _
  intro k hk
  obtain ⟨hk,he⟩ := mem_sdiff.mp hk
  exact by_contra fun hu => he (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,hu⟩)

lemma other_two (i : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ i ∧ b ≠ i := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  exact ⟨0,1,by decide⟩

theorem Masks.seven (hm : Masks u v A) (hn : 3 ≤ n) (ho : _root_.Odd n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (h : Tile A S) : S.card ≤ 7 := by
  obtain ⟨T,p,q,h⟩ := h
  choose! i j hij using h
  let z := fun x => (i x,j x)
  have hz : Set.InjOn z S := by
    intro x hx y hy heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    apply hm.inj hn he
    rw [hij x hx, hij y hy, h₁,h₂]
  by_contra! h₀
  have hm' : (S.image z)ᶜ.card ≤ 1 := by
    rw [card_compl,card_image_of_injOn hz,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨m,hm'⟩ := card_le_one_iff_subset_singleton.mp hm'
  let valid := fun a b => a ≠ m.1 ∨ b ≠ m.2
  have hx (a b : Fin 3) (h : valid a b) : ∃ x ∈ S, z x = (a,b) := by
    apply mem_image.mp
    by_contra hn'
    have hq := Prod.mk.inj (mem_singleton.mp (hm' (mem_compl.mpr hn')) :
      (a,b) = (m.1,m.2))
    exact h.elim (fun he => he hq.1) (fun he => he hq.2)
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  choose! X hX hf using hx
  have hg (a b) (h : valid a b) : A (X a b) = T \ {p a,q b} := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (hf a b h)
    rw [hij _ (hX a b h),e₁,e₂]
  have hi (a b c d) (h₁ : valid a b) (h₂ : valid c d) (e : X a b = X c d) :
      a = c ∧ b = d :=
    Prod.mk.inj ((hf a b h₁).symm.trans ((congrArg z e).trans (hf c d h₂)))
  obtain ⟨a,b,hab,ha,hb⟩ := other_two m.1
  obtain ⟨c,d,hcd,hc,hd⟩ := other_two m.2
  have hrow := hm.two_rows hn ho he (p := X a) (q := X b)
    (fun _ _ e => (hi _ _ _ _ (.inl ha) (.inl ha) e).2)
    (fun _ _ e => (hi _ _ _ _ (.inl hb) (.inl hb) e).2)
    (fun _ _ e => hab (hi _ _ _ _ (.inl ha) (.inl hb) e).1)
    (fun _ => hg _ _ (.inl ha)) (fun _ => hg _ _ (.inl hb)) c d
  have hl (k) (hk : k ≠ m.2) (l) : A (X l k) = T \ {q k,p l} := by
    rw [hg _ _ (.inr hk),pair_comm]
  have hcol := hm.two_rows hn ho he (p := fun l => X l c) (q := fun l => X l d)
    (fun _ _ e => (hi _ _ _ _ (.inr hc) (.inr hc) e).1)
    (fun _ _ e => (hi _ _ _ _ (.inr hd) (.inr hd) e).1)
    (fun _ _ e => hcd (hi _ _ _ _ (.inr hc) (.inr hd) e).2)
    (hl c hc) (hl d hd) a b
  have eq := no_square_keys ho hrow hcol
  exact hab (hi _ _ _ _ (.inl ha) (.inl hb) eq).1

end RankCompetition.NR01.Transfer
