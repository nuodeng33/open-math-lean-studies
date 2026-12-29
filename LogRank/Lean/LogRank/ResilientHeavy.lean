module

public import LogRank.ResilientGeneral

/-! The same extracted square keeps maximum depth throughout all sufficiently large dyadic restrictions under low-rank changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}

def Heavy (F : Fin m → Fin m → Bool) (r : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (l : X ↪ Fin m) (e : Y ↪ Fin m)
    (G : X → Y → Bool), Error F l e G (r/16) →
    r ≤ Fintype.card X → r ≤ Fintype.card Y →
    min (Fintype.card X) (Fintype.card Y) < 2^detCommComplexity G

theorem heavy (h : Both F r 8) (hr : (commMatrix F).rank = r) (hr' : 2 ≤ r) :
    Heavy F r := by
  intro X Y _ _ l e G hd hx hy
  have hh := rate h hr hr' (by decide) hd (by omega) hx hy
  omega

theorem damaged (hm : r ≤ 2^n) {S : Fin (2^n) → Fin (2^n) → Bool}
    (hs : Heavy S r)
    {G : Fin (2^n) → Fin (2^n) → Bool} (he : (commMatrix S - commMatrix G).rank ≤ r/16) :
    detCommComplexity G = n+1 := by
  have ht := hs _ _ (Function.Embedding.refl _) (Function.Embedding.refl _) G he
    (by simpa) (by simpa)
  rw [Fintype.card_fin,min_self] at ht
  exact le_antisymm (upper _) ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp ht)

theorem robust_witness {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hq : 2 ≤ q) (hm : q ≤ 2^n) (hd : 88*n*(n+1)+q < detCommComplexity f) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      let G := fun i j => f (l i) (e j)
      let r := (commMatrix G).rank
      q ≤ r ∧ Evasive.Joint r n G ∧ Heavy G r := by
  have he : limit n 8 q = 88*n*(n+1)+q := by unfold limit;ring
  obtain ⟨l,e,hr,hg⟩ := general (by decide : 2 ≤ 8) hq hm (he.trans_lt hd)
  exact ⟨l,e,hr,Evasive.joint (hq.trans hr)
    ((rank_le_card_height _).trans_eq (Fintype.card_fin _)) rfl hg,heavy hg rfl (hq.trans hr)⟩

end LogRank.Resilient
