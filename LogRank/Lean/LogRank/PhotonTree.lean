module

public import LogRank.PhotonSplit

/-! Each new answer is charged only for the information it adds, allowing arbitrary adaptive splits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

theorem algebra {c e x y z : ℝ} (hc : 0 < c) (he : 0 < e)
    (hl : q * log c ≤ -x) (hr : q * log e ≤ -y)
    (hs : p*(q * log (1/p)) + (1-p)*(q * log (1/(1-p))) ≤ p*x + (1-p)*y - z)
    (hp : p = c/(c+e)) : q * log (c+e) ≤ -z := by
  have ht := add_pos hc he
  have hq : 1-p = e/(c+e) := by
    rw [hp]
    field_simp
    ring
  have hp' : 0 < p := hp.trans_gt (div_pos hc ht)
  have hq' : 0 < 1-p := hq.trans_gt (div_pos he ht)
  have h₁ : log (1/p) = log (c+e) - log c := by
    rw [hp,one_div, inv_div, log_div ht.ne' hc.ne']
  have h₂ : log (1/(1-p)) = log (c+e) - log e := by
    rw [hq,one_div,inv_div,log_div ht.ne' he.ne']
  rw [h₁,h₂] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hl hp'.le,mul_le_mul_of_nonneg_left hr hq'.le]

variable [Fintype I]

theorem Tests.tree (h : Tests f z q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (S : Finset X) (hs : S.Nonempty) (hinj : Set.InjOn f S) :
    q * log S.card ≤ -(view z S).val := by
  induction S using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T.card ≤ 1
    · have he : T.card = 1 := le_antisymm ht hs.card_pos
      rw [he,Nat.cast_one,log_one,mul_zero]
      exact neg_nonneg.mpr ((view z T).nonpos (trace_one h.unit hs).le)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge ht)
    have hne : f i ≠ f j := fun he => hij (hinj hi hj he)
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hne
    let A := T.filter fun x => f x y = f i y
    have hsub : A ⊆ T := filter_subset _ _
    have hA : A.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    have hB : (T \ A).Nonempty :=
      ⟨j,mem_sdiff.mpr ⟨hj,fun hh => hy (mem_filter.mp hh).2.symm⟩⟩
    have hc : (A.card:ℝ)+(T \ A).card = T.card := by
      rw [add_comm]
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    have ha : A ⊂ T := ⟨hsub, fun hn => by
      obtain ⟨x,hx⟩ := hB
      exact (mem_sdiff.mp hx).2 (hn (mem_sdiff.mp hx).1)⟩
    have hb : T \ A ⊂ T := ⟨sdiff_subset,fun hn =>
      (mem_sdiff.mp (hn hi)).2 (mem_filter.mpr ⟨hi,rfl⟩)⟩
    have hleft := ih A ha hA (hinj.mono ha.1)
    have hright := ih (T \ A) hb hB (hinj.mono hb.1)
    have hsplit := h.charge hq hq' hsub hA hB y (f i y)
      (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩))
    rw [← hc]
    exact algebra (card_pos hA) (card_pos hB) hleft hright hsplit (by rw [hc])

end LogRank.Photon
