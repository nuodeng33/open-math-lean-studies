module

public import RankCompetition.NR01.ShadowDualTurn

/-!
# Propagation of the omitted coordinate at every third vertex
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

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U V : Finset (Fin r)} {p : Fin r}

theorem shared_iff : p ∈ F.B i ↔ p ∈ F.A i ∧ p ∈ F.A (i+1) := by
  constructor
  · exact fun h => ⟨F.B_left _ h,F.B_right _ h⟩
  intro h
  by_contra hn
  have hcard : (insert p (F.B i)).card = d := by rw [card_insert_of_notMem hn,F.B_size]
  have h1 : insert p (F.B i) = F.A i := eq_of_subset_of_card_le
    (insert_subset h.1 (F.B_left i)) (by rw [hcard,F.cols.1])
  have h2 : insert p (F.B i) = F.A (i+1) := eq_of_subset_of_card_le
    (insert_subset h.2 (F.B_right i)) (by rw [hcard,F.cols.1])
  exact (cyclic_step F.size i).1 (F.A_inj (h1.symm.trans h2))

theorem initial_mark (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hs' : 2*(r+1-d+1) < n) :
    ∃ i p, F.Mark i p := by
  obtain ⟨x,U,hx⟩ : ∃ x, F.middle x := by
    rcases F.covered hn hs hs' 0 with h|h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  obtain ⟨p,hpu,hp,e⟩ := F.missing hx.size hx.here
  exact ⟨x,p,hp,by rw [e,insert_erase hpu];exact hx⟩

theorem third_mark (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hs' : 2*(r+1-d+1) < n) (h : F.Mark i p) : F.Mark (i+1+1+1) p := by
  have h1 : ¬ F.middle (i+1) := by
    rintro ⟨V,hv⟩
    exact F.no_adjacent hn hs h.2 hv
  have h2 : ¬ F.middle (i+1+1) := by
    rintro ⟨V,hv⟩
    exact F.no_skip hn hs hv (V := insert p (F.A i)) (by rw [add_sub_cancel_right];exact h.2)
  have h3 := F.covered hn hs hs' (i+1+1)
  rw [add_sub_cancel_right] at h3
  obtain ⟨V,hv⟩ := (h3.resolve_left h1).resolve_left h2
  obtain ⟨W,hw,hw1,hw2⟩ := F.edge_set (i+1)
  obtain ⟨t,g⟩ := F.two_only hn hs hw hw1 hw2 h1 h2
  rw [add_sub_cancel_right] at g
  have hpi := F.block_entry h.2.next (cyclic_step F.size _).1.symm
  have ht := g.fixed _ hw1
  have hbn : t ∉ F.B i := fun e => notMem_erase _ _ (g.left e)
  have ht' : insert t (F.B i) = F.A (i+1) := by
    apply eq_of_subset_of_card_le (insert_subset ht (F.B_right _))
    rw [card_insert_of_notMem hbn,F.B_size,F.cols.1]
  rw [← ht'] at hpi
  have hpt := (mem_insert.mp hpi).resolve_right (fun e => h.1 (F.B_left _ e))
  subst t
  have hp : p ∉ F.A (i+1+1+1) := fun e =>
    notMem_erase _ _ (g.right (F.shared_iff.mpr ⟨g.fixed _ hw2,e⟩))
  have hprev := hv.prev
  rw [add_sub_cancel_right] at hprev
  have hpV := F.mem_block.mp hprev (g.fixed _ hw2)
  have he : insert p (F.A (i+1+1+1)) = V := by
    apply eq_of_subset_of_card_le (insert_subset hpV (F.mem_block.mp hv.here))
    rw [card_insert_of_notMem hp,F.cols.1,hv.size]
  exact ⟨hp,by rw [he];exact hv⟩

open Fin.CommRing

theorem jump (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hs' : 2*(r+1-d+1) < n)
    (h : F.Mark i p) (j : Fin n) : F.Mark (i+j+j+j) p := by
  have hall (m : ℕ) :
      F.Mark (i+(m:Fin n)+(m:Fin n)+(m:Fin n)) p := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Nat.cast_succ,
        show i+((m:Fin n)+1)+((m:Fin n)+1)+((m:Fin n)+1) =
          i+(m:Fin n)+(m:Fin n)+(m:Fin n)+1+1+1 by abel]
      exact F.third_mark hn hs hs' ih
  have he : (j.val : Fin n) = j := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt j.isLt]
  simpa only [he] using hall j.val

include F in
theorem joint_impossible (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hs' : 2*(r+1-d+1) < n) : False := by
  obtain ⟨i,p,h⟩ := F.initial_mark hn hs hs'
  obtain ⟨j,he,hl⟩ := F.gain hn hs h
  have hj : j+j = i+i := by
    apply root_inj n
    rw [add_root,add_root,show root j = -root i by linear_combination he]
    ring
  have h' := F.jump hn hs hs' h (j-i)
  have e : i+(j-i)+(j-i)+(j-i) = j := by
    rw [show i+(j-i)+(j-i)+(j-i) = j+(j+j)-(i+i) by abel,hj,add_sub_cancel_right]
  rw [e] at h'
  obtain ⟨k,hk,hl'⟩ := F.gain hn hs h'
  have hki := root_inj n (show root k = root i by linear_combination hk - he)
  exact hl.not_ge (hki ▸ hl'.le)

end Joint

end RankCompetition.NR01.Odd.Cubic
