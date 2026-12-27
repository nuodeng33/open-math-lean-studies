module

public import LogRank.SampleCost

/-! From dense full strips to rigidity on every square in a large host.
The direction with a communication lower bound uses only monochromatic
rectangles. The converse uses arbitrary real-valued edits. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Sample

open Finset LogRankConjecture
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r N B L H a d k : ℕ}

/-- Every square on r distinct positions resists all changes of up
to L entries, with no restriction on the real replacement values. -/
def Rigid (g : Fin N → Fin N → Bool) (r L : ℕ) : Prop :=
  ∀ (e d : Fin r ↪ Fin N) (A : Matrix (Fin r) (Fin r) ℝ), A.rank ≤ (r+1)/2 →
    L < nnz (square g e d - A)

theorem rigid_iff (g : Fin N → Fin N → Bool) :
    Rigid g r L ↔ ¬ HasSquare g r L := by
  unfold Rigid HasSquare Flexible
  simp

theorem strip_at_scale [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hr : (bitMatrix f).rank ≤ r)
    (h : SquareRule r N (r*B)) (hb : 64*(B+1) ≤ r)
    (hh : 0 < H) (he : r+1 ≤ 2^H) (hN : N ≤ 2^H) (hB : B ≤ H) :
    (∃ A : Finset X, Fintype.card X ≤ 2^(2*charge H+2)*A.card ∧ Thin f (r-r/16) A) ∨
    (∃ V : Finset Y, Fintype.card Y ≤ 2^(2*charge H+2)*V.card ∧
      Thin (Function.swap f) (r-r/16) V) := by
  obtain ⟨hs,hn,hu,hl⟩ := usable_positions hb
  exact large_strip f hr h hs hn hu (fee_cost hh he hN hB (by omega) hl (by omega))
    (degree_cost hh he hB (by omega) hl)

/-- A sufficiently stable table can supply arbitrarily many host
positions up to the explicit budget. Its rank is the local square size. -/
theorem rigid_of_stable (hs : Stable f 0 a) (hr : (bitMatrix f).rank = r) (hr' : 2 ≤ r)
    (hh : 0 < H) (he : r+1 ≤ 2^H) (hN : N ≤ 2^H) (hB : B ≤ H)
    (ha : barrier H ≤ a) :
    ∃ g : Fin N → Fin N → Bool, (bitMatrix g).rank ≤ r ∧ Rigid g r (r*B) := by
  let _ := hs.left
  let _ := hs.right
  have hx : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hh
  have hb : 64*(B+1) ≤ r := by
    by_contra! hsmall
    unfold barrier at ha
    have h1 := Sparse.low_rank hs (by omega)
    omega
  have hn : 32*(2*charge H+2+1) ≤ a := by unfold barrier at ha; unfold charge; omega
  have hq : 0 < r-r/16 := by omega
  have hc : 32*(r-r/16)+r ≤ 32*r := by omega
  by_contra! hbad
  have h : SquareRule r N (r*B) := by
    intro g hg
    exact not_not.mp fun h' => hbad g hg ((rigid_iff g).mpr h')
  rcases strip_at_scale f hr.le h hb hh he hN hB with ⟨U,hu,ht⟩|⟨V,hv,ht⟩
  · exact hs.strip_barrier hq (by decide : 0 < 32) (by rw [hr]; exact hc) hn U hu ht
  exact hs.swap.strip_barrier hq (by decide : 0 < 32)
    (by rw [swap_rank,hr]; exact hc) hn V hv ht

theorem positions_inside {A : Finset (Fin N)} (h : r ≤ A.card) :
    ∃ e : Fin r ↪ Fin N, ∀ i, e i ∈ A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin r) ≤
    Fintype.card ↥A by rw [Fintype.card_fin,Fintype.card_coe]; exact h)
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

theorem square_of_covers {g : Fin N → Fin N → Bool}
    (hr : 0 < r) (hN : (k+k)*r ≤ N) (hk : 0 < k)
    (h₀ : Covers g false k) (h₁ : Covers g true k) : HasSquare g r L := by
  obtain ⟨U,_,V,_,hu,hv,c,hc⟩ := large_block_of_covers hk h₀ h₁ univ univ
  rw [card_univ,Fintype.card_fin] at hu hv
  obtain ⟨e,he⟩ := positions_inside (Nat.le_of_mul_le_mul_left (hN.trans hu) (by omega))
  obtain ⟨d,hd⟩ := positions_inside (Nat.le_of_mul_le_mul_left (hN.trans hv) (by omega))
  refine ⟨e,d,square g e d,?_,?_⟩
  · have hh : (square g e d).rank ≤ c.toNat :=
      bit_block_rank (f := g) e d (fun i j => hc _ (he i) _ (hd j))
    exact hh.trans ((by cases c <;> decide : c.toNat ≤ 1).trans (by omega))
  simp [nnz]

theorem Rigid.communication {g : Fin N → Fin N → Bool} (hg : Rigid g r L)
    (hr : 0 < r) (hN : 2^(d+1)*r ≤ N) : d < detCommComplexity g := by
  by_contra! hc
  have hp := (computes_iff g).mpr hc
  exact (rigid_iff g).mp hg (square_of_covers hr
    (by rw [← mul_two,← pow_succ]; exact hN) (Nat.two_pow_pos d)
    (hp.covers false) (hp.covers true))

end LogRank.Sample
