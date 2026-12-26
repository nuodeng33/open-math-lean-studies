module

public import RankCompetition.NR01.ShadowFront

/-!
# Reflecting a pair of consecutive clean stars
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

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}


variable {U : Finset (Fin r)} {p : Fin r}

theorem invert_roots (i : Fin n) : root i * root (-i) = 1 := by
  have he : n ∣ i.val + (-i).val := Nat.dvd_of_mod_eq_zero (by
    rw [← Fin.val_add,add_neg_cancel,Fin.val_zero])
  obtain ⟨k,hk⟩ := he
  rw [root_power,root_power,← pow_add,hk,pow_mul,
    (Complex.isPrimitiveRoot_exp n (NeZero.ne _)).pow_eq_one,one_pow]

omit [NeZero n] in
theorem reindexed {H : Fin n → Fin r → ℝ} {X : Finset (Fin n)} {f : Fin n → Fin n}
    (h : Available H d X) (hf : Function.Involutive f) :
    Available (fun i => H (f i)) d (X.image f) := by
  refine ⟨fun _ => h.1 _,?_⟩
  intro i hi s hs
  have hx : f i ∉ X := fun he => hi (mem_image.mpr ⟨_,he,hf _⟩)
  obtain ⟨j,hj⟩ := h.2 _ hx _ hs
  exact ⟨f j,by simpa only [hf j] using hj⟩

def mirror : Restricted n r d where
  size := F.size
  dim := F.dim
  pos := F.pos
  H := fun i => F.H (-i)
  U := fun i => F.U (-i-1)
  nonneg := fun _ => F.nonneg _
  row_nonneg := fun _ => F.row_nonneg _
  prod := by
    intro a i
    rw [F.prod,← slack_swap i a,shifted_slack,shifted_slack,
      show -i - (-a-1) = a+1-i by abel]
  X := F.X.image (fun i => -i)
  Y := F.Y.image fun i => -i-1
  cols := reindexed F.cols neg_involutive
  rows := reindexed F.rows (fun _ => by abel)

theorem mirror_center : F.mirror.Center U i ↔ F.Center U (-i) := by
  simp only [Center,F.mirror.mem_block,F.mem_block]
  change U.card = d+1 ∧ F.A (-(i-1)) ⊆ U ∧ F.A (-i) ⊆ U ∧ F.A (-(i+1)) ⊆ U ↔ _
  rw [show -(i-1) = -i+1 by abel,show -(i+1) = -i-1 by abel]
  tauto

theorem rear_gain (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hl : i ∉ F.X) (hr : i+1 ∉ F.X) (ha : i+1 ∉ F.Y) (hi : ¬F.Turn (i+1))
    (hc : F.Center U i) (hp : p ∉ F.A i) (hpu : p ∈ U) : F.Gain i p := by
  let j := -(i+1)
  have hj : -j = i+1 := neg_neg _
  have hj' : -(j+1) = i := by unfold j;abel
  have he : F.mirror.Gain (j+1) p := by
    apply F.mirror.front_gain hn hsize _ _ _ _ _ _ hpu
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact hr (by rw [← hj,← e,neg_neg];exact hx)
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact hl (by rw [← hj',← e,neg_neg];exact hx)
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      have eq : x = i+1 := by rw [← hj,← sub_left_inj.mp e,neg_neg]
      exact ha (eq ▸ hx)
    · rintro ⟨V,hV⟩
      exact hi ⟨V,hj ▸ (F.mirror_center.mp hV)⟩
    · rw [F.mirror_center,hj']
      exact hc
    change p ∉ F.A (-(j+1))
    rw [hj']
    exact hp
  obtain ⟨y,hy,hg⟩ := he
  change F.H (-(j+1)) p < F.H (-y) p at hg
  refine ⟨-y,?_,hj' ▸ hg⟩
  rw [← hj']
  have hz (a : Fin n) : root a ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero (hz (j+1)) (hz y))
  linear_combination root y * invert_roots (j+1) + root (j+1) * invert_roots y + hy
end Restricted

end RankCompetition.NR01.Odd.Cubic
