module

public import RankCompetition.NR01.TransferRectangleGrid
public import RankCompetition.NR01.TransferVisible

/-! In a family with two independent ternary choices of omitted labels,
each fixed outside pattern accounts for at most eight polygon positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {S : Finset (Fin n)}

def Tile (A : Fin n → Finset (Fin r)) (S : Finset (Fin n)) :=
  ∃ (T : Finset (Fin r)) (p q : Fin 3 → Fin r), ∀ x ∈ S,
    ∃ i j, A x = T \ {p i, q j}

lemma omit_swap {I : Type*} [DecidableEq I] (T : Finset I) (a b c : I) :
    (T \ {a,b}) \ (T \ {a,c}) ⊆ {c} := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  obtain ⟨h₁,h₃⟩ := mem_sdiff.mp h₁
  exact (mem_insert.mp (show i ∈ ({a,c} : Finset I) from
    by_contra fun h => h₂ (mem_sdiff.mpr ⟨h₁,h⟩))).resolve_left
      (fun he => h₃ (mem_insert.mpr (Or.inl he)))

theorem Masks.eight (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (h : Tile A S) : S.card ≤ 8 := by
  obtain ⟨T,p,q,h⟩ := h
  choose! i j hij using h
  let z := fun x => (i x,j x)
  have hz : Set.InjOn z S := by
    intro x hx y hy heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    apply hm.inj hn he
    rw [hij x hx, hij y hy, h₁,h₂]
  by_contra! h₀
  have hfull : S.image z = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hz,card_univ,Fintype.card_prod,Fintype.card_fin]
    omega
  have hx (a b : Fin 3) : ∃ x ∈ S, z x = (a,b) :=
    mem_image.mp (show (a,b) ∈ S.image z by rw [hfull];simp)
  choose X hX hf using hx
  have hg (a b) : A (X a b) = T \ {p a, q b} := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (hf a b)
    rw [hij _ (hX a b),e₁,e₂]
  have hi (a b c d) (e : X a b = X c d) : a = c ∧ b = d :=
    Prod.mk.inj ((hf a b).symm.trans ((congrArg z e).trans (hf c d)))
  apply hm.no_grid hn hv he X
  refine ⟨hi,?_⟩
  intro a c b d hac hbd
  have h₁ : A (X a b) \ A (X a d) ⊆ {q d} := by
    rw [hg,hg]
    exact omit_swap _ _ _ _
  have h₂ : A (X a b) \ A (X c b) ⊆ {p c} := by
    rw [hg,hg,pair_comm (p a),pair_comm (p c)]
    exact omit_swap _ _ _ _
  refine ⟨q d,p c,?_,h₁,h₂,?_⟩
  · intro e
    rw [e] at h₁
    have he' := hm.no_fork hn he
      (fun hu => hbd (hi a b a d hu).2) (fun hu => hac (hi a b c b hu).1) h₁ h₂
    exact hac (hi _ _ _ _ he').1
  rw [hg,hg,pair_comm (q d)]
  intro k hk
  obtain ⟨hk,hne⟩ := mem_sdiff.mp hk
  exact by_contra fun hu => hne (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,hu⟩)

theorem Masks.tile_bound {J : Type*} [DecidableEq J]
    (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (key : Fin n → J) (ht : ∀ c ∈ univ.image key, Tile A (univ.filter (fun x => key x = c))) :
    n ≤ 8 * (univ.image key).card := by
  have hb := sum_le_sum (s := univ.image key) (fun c hc => hm.eight hn hv he (ht c hc))
  rw [← card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem key hx),
      card_univ,Fintype.card_fin,sum_const,smul_eq_mul,mul_comm] at hb
  exact hb

theorem Masks.lower_tiles {J : Type*} [DecidableEq J]
    (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (key : Fin n → J) (ht : ∀ c ∈ univ.image key, Tile A (univ.filter (fun x => key x = c)))
    (hr : 6 ≤ r)
    (hk : 8 * (univ.image key).card^2 ≤ (8 + r%2) * 2^(r-6)) :
    prediction n ≤ r := by
  apply prediction_of_capacity hn
  have he' := Nat.pow_le_pow_left (hm.tile_bound hn hv he key ht) 2
  have hpow : 2^r = 64*2^(r-6) := by
    calc
      _ = 2^(6+(r-6)) := by rw [Nat.add_sub_of_le hr]
      _ = _ := by rw [pow_add];norm_num
  rw [hpow]
  linarith only [he',hk]

end RankCompetition.NR01.Transfer
