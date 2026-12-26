module

public import RankCompetition.NR01.RefinedSymbols

/-!
A short checksum for binary words. The first two power sums,
reduced modulo suitable integers, recover the missing set once
at most two entries have been changed in each direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

namespace Guard

abbrev Color (t : ℕ) := Fin (t+1) × ZMod (2*t+1) × ZMod (2*t^2+1)

def color (A : Finset (Fin t)) : Color t :=
  (⟨A.card,Nat.lt_succ_of_le (card_le_univ _ |>.trans (Fintype.card_fin _).le)⟩,
    (↑(∑ i ∈ A, i.val) : ZMod (2*t+1)),
    (↑(∑ i ∈ A, i.val^2) : ZMod (2*t^2+1)))

private theorem strip (A B : Finset (Fin t)) (f : Fin t → ℕ) :
    ∑ i ∈ A \ B, f i + ∑ i ∈ A ∩ B, f i = ∑ i ∈ A, f i := by
  have e : A \ (A ∩ B) = A \ B := by ext x; simp
  simpa only [e] using sum_sdiff (f:=f) (show A ∩ B ⊆ A from inter_subset_left)

private theorem small_sum {A B : Finset (Fin t)} {b : ℕ}
    (f : Fin t → ℕ) (h : ∀ i, f i ≤ b)
    (hc : (A \ B).card ≤ 2) (hd : (B \ A).card ≤ 2)
    (hs : ((∑ i ∈ A, f i : ℕ) : ZMod (2*b+1)) = ↑(∑ i ∈ B, f i : ℕ)) :
    ∑ i ∈ A \ B, f i = ∑ i ∈ B \ A, f i := by
  have hu (X : Finset (Fin t)) (hx : X.card ≤ 2) : ∑ i ∈ X, f i < 2*b+1 := by
    have hw := sum_le_sum (s:=X) (fun i _ => h i)
    rw [sum_const,smul_eq_mul] at hw
    exact Nat.lt_succ_of_le (hw.trans (Nat.mul_le_mul_right b hx))
  rw [← strip A B,← strip B A, inter_comm B A,Nat.cast_add,Nat.cast_add] at hs
  have he := congrArg ZMod.val (add_right_cancel hs)
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hu _ hc),
    Nat.mod_eq_of_lt (hu _ hd)] at he

private theorem pair {x y u v : Fin t}
    (hs : x.val+y.val = u.val+v.val) (hq : x.val^2+y.val^2 = u.val^2+v.val^2) :
    x = u ∨ x = v := by
  have hv : (x.val:ℤ)+y.val = u.val+v.val := by exact_mod_cast hs
  have hw : (x.val:ℤ)^2+y.val^2 = u.val^2+v.val^2 := by exact_mod_cast hq
  have hz : ((x.val:ℤ)-u.val)*(x.val-v.val)=0 := by
    have ha : (y.val:ℤ)=u.val+v.val-x.val := by omega
    rw [ha] at hw
    nlinarith only [hw]
  rcases mul_eq_zero.mp hz with h|h
  · left;exact Fin.ext (by omega)
  right;exact Fin.ext (by omega)

theorem far {A B : Finset (Fin t)} (hne : A ≠ B) (he : color A = color B) :
    2 < (A \ B).card := by
  have hc : A.card = B.card := congrArg (fun z => z.1.val) he
  have hd : (A \ B).card = (B \ A).card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B] at h₂
    omega
  by_contra! hw
  have hp := small_sum (A:=A) (B:=B) (b:=t) (fun i => i.val) (fun i => i.isLt.le)
    hw (by omega) (congrArg (fun z => z.2.1) he)
  have hq := small_sum (A:=A) (B:=B) (b:=t^2) (fun i => i.val^2)
    (fun i => Nat.pow_le_pow_left i.isLt.le 2) hw (by omega) (congrArg (fun z => z.2.2) he)
  have hn {i : Fin t} (hx : i ∈ A \ B) (hy : i ∈ B \ A) : False :=
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hz : (A \ B).card ≠ 0 := by
    intro h
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) hc.ge)
  by_cases h : (A \ B).card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp h
    obtain ⟨y,hy⟩ := card_eq_one.mp (hd.symm.trans h)
    simp only [hx,hy,sum_singleton] at hp
    exact hn (i:=x) (by simp [hx]) (by simp [hy,Fin.ext hp])
  obtain ⟨x,y,hxy,h₁⟩ := card_eq_two.mp (show (A \ B).card = 2 by omega)
  obtain ⟨u,v,huv,h₂⟩ := card_eq_two.mp (show (B \ A).card = 2 by omega)
  simp [h₁,h₂,hxy,huv] at hp hq
  exact hn (i:=x) (by simp [h₁]) (by simpa [h₂] using pair (x:=x) (y:=y) (u:=u) (v:=v) hp hq)

end Guard

end RankCompetition.NR01.Refined
