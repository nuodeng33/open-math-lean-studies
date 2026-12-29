module

public import LogRank.PeriodBias

/-! A large subcoset carrying shifts with small spectrum outside its annihilator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

theorem balanced_slice (hG : Spread.Binary G) (h : Signs χ)
    (hs : S.Nonempty) (hd : Diffs S H) (hb : (points H).card^2 ≤ 2^k*S.card^2) :
    ∃ (K : AddSubgroup G) (V : Finset G), (points H).card ≤ 2^k*(points K).card ∧
      V.Nonempty ∧ V ⊆ S ∧ Diffs V K ∧ Balanced χ K V := by
  induction k using Nat.strongRecOn generalizing H S
  rename_i k ih
  by_cases ha : Balanced χ H S
  · exact ⟨H,S,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),hs,Subset.rfl,hd,ha⟩
  unfold Balanced at ha
  push Not at ha
  obtain ⟨i,hi,he⟩ := ha
  obtain ⟨V,hv,hne,hl,hv'⟩ := bias_count h hs i he
  have ht := half hG h hi
  have hr : Diffs V (cut h H i) :=
    fun _ hx _ hy => ⟨hd _ (hv hx) _ (hv hy),hv' _ hx _ hy⟩
  cases k with
  | zero =>
    have hk : (points H).card ≤ S.card := by
      rw [pow_zero,one_mul] at hb
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hb
    have hu := hr.le hne
    have hp := card_pos.mpr hs
    omega
  | succ k =>
    obtain ⟨K,W,hsize,hwn,hws,hwk,hw⟩ := ih k (Nat.lt_succ_self k) hne hr
      (improve_price hb ht hl)
    refine ⟨K,W,?_,hwn,hws.trans hv,hwk,hw⟩
    rw [ht,pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ hsize

theorem balance (hG : Spread.Binary G) (h : Signs χ)
    (hb : Fintype.card G ≤ 2^k*S.card) {P : G → Prop}
    (hp : ∀ a ∈ S, ∀ b ∈ S, P (a+b)) :
    ∃ (H : AddSubgroup G) (U : Finset G), Fintype.card G ≤ 2^(2*k)*(points H).card ∧
      U.Nonempty ∧ U ⊆ points H ∧ Balanced χ H U ∧ ∀ u ∈ U, P u := by
  have hs := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hb))
  have hh : (points (⊤ : AddSubgroup G)).card^2 ≤ 2^(2*k) * S.card^2 := by
    rw [all_points,card_univ,Nat.mul_comm 2 k,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left hb _
  obtain ⟨K,V,hk,hv,hvs,hvk,h⟩ := balanced_slice hG h hs
    (H := ⊤) (fun _ _ _ _ => trivial) hh
  rw [all_points,card_univ] at hk
  obtain ⟨a,ha⟩ := hv
  refine ⟨K,move a V,hk,⟨_,move_mem (u := a) ha⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_points.mpr (hvk _ ha y hy)
  · intro i hi
    rw [move_sign ‹Signs χ›]
    exact h i hi
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hp a (hvs ha) y (hvs hy)

end LogRank.Periods
