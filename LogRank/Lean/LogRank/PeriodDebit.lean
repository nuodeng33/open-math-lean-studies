module

public import LogRank.PeriodSection

/-! A density gain spends at most the subspace index and recovers one bit of column density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}
variable {H : AddSubgroup G} {x : G}

theorem debit (hG : Spread.Binary G)
    (hn : Fintype.card G ≤ 2^n * B.card)
    (hi : Fintype.card G ≤ 2^e * (points H).card)
    (hg : 2 * B.card * (points H).card < Fintype.card G * (sectionAt B H x).card) :
    0 < n ∧ Fintype.card H ≤ 2^(n-1) * (window B H x).card ∧
      B.card ≤ 2^e * (window B H x).card := by
  rw [← subgroup_count] at hi hg
  rw [← window_count hG] at hg
  have hh : 2 * Fintype.card H < 2^n * (window B H x).card := by
    have h := hg.trans_le (Nat.mul_le_mul_right _ hn)
    rw [mul_comm 2,mul_assoc,mul_comm (2^n),mul_assoc B.card (2^n)] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have ht : 0 < n := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero,one_mul] at hh
    have := card_le_univ (window B H x)
    omega
  refine ⟨ht,?_,?_⟩
  · rw [show n = (n-1)+1 by omega,pow_succ',mul_assoc] at hh
    exact (Nat.lt_of_mul_lt_mul_left hh).le
  have h := hg.trans_le (Nat.mul_le_mul_right _ hi)
  rw [mul_comm (2^e),mul_assoc (Fintype.card H),mul_comm (Fintype.card H)] at h
  have := Nat.lt_of_mul_lt_mul_right h
  omega

omit [Fintype G] [AddCommGroup G] in
theorem Block.mono (h : Block f A B d) (hd : d ≤ e) : Block f A B e := by
  obtain ⟨R,hr,V,hv,ha,hb,hf⟩ := h
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  exact ⟨R,hr,V,hv,ha.trans (Nat.mul_le_mul_right _ he),hb.trans (Nat.mul_le_mul_right _ he),hf⟩

theorem combine (ha : r ≤ 2^e * s) (hb : s ≤ 2^d * m) : r ≤ 2^(e+d)*m := by
  rw [pow_add,mul_assoc]
  exact ha.trans (Nat.mul_le_mul_left _ hb)

omit [Fintype G] [AddCommGroup G] in
theorem Block.expand {R : Finset X} (h : Block f R S d) (hr : R ⊆ A) (hs : S ⊆ B)
    (ha : A.card ≤ 2^e * R.card) (hb : B.card ≤ 2^e * S.card) : Block f A B (e+d) := by
  obtain ⟨T,ht,V,hv,h₁,h₂,hc⟩ := h
  exact ⟨T,ht.trans hr,V,hv.trans hs,combine ha h₁,combine hb h₂,hc⟩

theorem Block.of_window (h : Block (onCoset f H x) A (window B H x) d)
    (hb : B.card ≤ 2^e * (window B H x).card) : Block f A B (e+d) := by
  obtain ⟨T,ht,V,hv,h₁,h₂,b,hc⟩ := h
  refine ⟨T,ht,V.image (shift H x),?_,combine (Nat.le_mul_of_pos_left _
    (Nat.two_pow_pos e)) h₁,?_,b,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (hv hy)).2
  · rw [card_image_of_injective _ (shift_injective _ _)]
    exact combine hb h₂
  intro a ha z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact hc a ha y hy

end LogRank.Periods
