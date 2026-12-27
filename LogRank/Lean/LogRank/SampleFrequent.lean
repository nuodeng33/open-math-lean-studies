module

public import LogRank.SampleEncode

/-! Transfer from real-valued edits of ordered squares to full strips.
The inputs are finite cardinalities. The proof counts the cost of
selecting pivots after seeing the sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {r h n L C N : ℕ}

theorem validation (f : X → Y → Bool) (u : Fin r → X)
    (hs : (r+1)/2 + L/(n+1) + n ≤ r)
    (hn : 0 < n) (hfee : C*fee r n L ≤ (2^h)^n)
    (hdegree : batchBase r h n 1 ^ L ≤ (2^h)^n)
    (V : Finset (Fin r → Y)) (hv : Fintype.card Y^r ≤ C*V.card)
    (hf : ∀ v ∈ V, Flexible (square f u v) ((r+1)/2) L)
    (hr : (bitMatrix f).rank ≤ r) (hu : r ≤ ((bitMatrix f).submatrix u id).rank+n) :
    ∃ A : Finset Y, Fintype.card Y ≤ 2^(2*h+2)*A.card ∧
      Thin (Function.swap f) (shrink r+n+n) A := by
  have hp : V.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hv))
  obtain ⟨z,S,_,hS,hz⟩ := fix_code V hp
    (fun z : Description r n L => fun v => Described (square f u v) ((r+1)/2) z)
    (fun v hv => describe (hf v hv) hs)
  have hh : Fintype.card Y^r ≤ (2^h)^n*S.card := by
    apply le_trans (hv.trans (Nat.mul_le_mul_left _ hS))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left C (description_card _ _ _)).trans hfee)
  obtain ⟨w,T,ht,hT⟩ := leave z.1 S hh
  have hsp : S.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hh))
  obtain ⟨v,hv⟩ := hsp
  have hq := (hz v hv).1
  have he := (hz v hv).2.2.1
  refine masked_batch f u (fun i => mask z.2.2.val (z.1 i))
    (design (square f u w) z) (design_degree _ _) hn hq ?_ T ht ?_ hr hu he
  · rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by unfold batchBase; omega) z.2.2.property).trans hdegree
  intro t hmem
  obtain ⟨a,ha,rfl,hea⟩ := hT t hmem
  exact design_match f u a w z (hz a ha) hea

/-- One square uses r distinct positions on each side of the test host.
The host may itself be sampled with repetitions. -/
def HasSquare (g : Fin N → Fin N → Bool) (r L : ℕ) : Prop :=
  ∃ (e d : Fin r ↪ Fin N), Flexible (square g e d) ((r+1)/2) L

def SquareRule (r N L : ℕ) : Prop :=
  ∀ g : Fin N → Fin N → Bool, (bitMatrix g).rank ≤ r → HasSquare g r L

variable [Nonempty X]

theorem large_strip {h' : ℕ} (f : X → Y → Bool) (hr : (bitMatrix f).rank ≤ r)
    (h : SquareRule r N L)
    (hs : (r+1)/2 + L/(n+1) + n ≤ r) (hn : 0 < n) (hu : shrink r+n+n ≤ r-n)
    (hfee : 2*(N^r*N^r)*fee r n L ≤ (2^h')^n)
    (hdegree : batchBase r h' n 1 ^ L ≤ (2^h')^n) :
    (∃ A : Finset X, Fintype.card X ≤ 2^(2*h'+2)*A.card ∧ Thin f (r-n) A) ∨
    (∃ B : Finset Y, Fintype.card Y ≤ 2^(2*h'+2)*B.card ∧ Thin (Function.swap f) (r-n) B) := by
  let P (u : Fin r → X) (v : Fin r → Y) := Flexible (square f u v) ((r+1)/2) L
  have hh (a : Fin N → X) (b : Fin N → Y) :
      ∃ (e d : Fin r ↪ Fin N), P (a ∘ e) (b ∘ d) :=
    h (fun i j => f (a i) (b j)) ((rank_pullInputs f a b).trans hr)
  obtain ⟨T,ht,hT⟩ := host_to_pairs P hh
  obtain ⟨U,hU,hv⟩ := many_sections T P (C := N^r*N^r)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using ht) hT
  simp only [Fintype.card_fun,Fintype.card_fin] at hU hv
  by_cases ht' : ∃ u ∈ U, r ≤ ((bitMatrix f).submatrix u id).rank+n
  · obtain ⟨u,hmem,hh'⟩ := ht'
    obtain ⟨V,hV,hf⟩ := hv _ hmem
    obtain ⟨B,hb,hl⟩ := validation f u hs hn hfee hdegree V hV hf hr hh'
    exact Or.inr ⟨B,hb,hl.mono hu⟩
  push Not at ht'
  have hl : 2*(N^r*N^r)*r^n ≤ (2^h')^n :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos r)
      (pow_pos (Nat.succ_pos (r*r)) L)))).trans hfee
  obtain ⟨A,ha,hA⟩ := frequent_drop (bitMatrix f) hn U hU hl
    (fun a ha => (ht' a ha).le)
  exact Or.inl ⟨A,ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by omega))),hA⟩

end LogRank.Sample
