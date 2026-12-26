module

public import RankCompetition.NR01.ShadowCenters

/-!
# Separation of centers on the full cycle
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

variable {U V : Finset (Fin r)}

theorem not_four (hn : 35 ≤ n) (x : Fin n) : x-1 ≠ x+1+1 := by
  intro e
  have h := congrArg (· + 1) e
  rw [sub_add_cancel] at h
  have ht := dist_three hn x
  rw [← h,sub_self,Fin.val_zero] at ht
  omega

theorem no_skip (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hR : F.Center U (x+1)) (hL : F.Center V (x-1)) : False := by
  have hu := hR.size
  have hv := hL.size
  have hxU : x ∈ F.block U := by simpa using hR.prev
  have hxV : x ∈ F.block V := by simpa using hL.next
  have hi := hR.here
  have hj := hL.here
  have hxi := (cyclic_step F.size x).1
  have hxj : x ≠ x-1 := fun e => hxi ((congrArg (· + 1) e).trans (sub_add_cancel _ _)).symm
  have hij : x+1 ≠ x-1 := by
    intro e
    have he := congrArg (·+1) e
    rw [sub_add_cancel] at he
    exact (cyclic_step F.size x).2 he.symm
  obtain ⟨t,ht,z,hxj',hz,hoz⟩ := F.center_push hn hsize hR hxU hxi hxj
    (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨s,hs,w,hxi',hw,how⟩ := F.center_push hn hsize hL hxV hxj hxi
    (Or.inl ⟨rfl,rfl⟩)
  have hUV : U ≠ V := by
    intro heq
    obtain ⟨_,_,_,_,_,_,he⟩ := F.gate_center hn hsize hR
    rw [← heq,he,add_sub_cancel_right,mem_insert,mem_insert,mem_singleton] at hj
    exact hj.elim hxj.symm (fun h => h.elim hij.symm (not_four hn x))
  have hts : t ≠ s := by
    intro e
    subst s
    exact hij ((F.move ht).unique ⟨hxi'.out,hxi'.kept⟩ ⟨hxj'.out,hxj'.kept⟩)
  obtain ⟨p,hpu,hp,he⟩ := F.missing hu hxU
  have hu' : insert p (F.A x) = U := by rw [he,insert_erase hpu]
  have hpi : p ∈ F.A (x+1) := F.block_entry (by rw [hu'];exact hi) hxi.symm
  have hpj : p ∉ F.A (x-1) := by
    intro e
    have hs' := insert_subset (F.mem_block.mp hj e) (F.mem_block.mp hxV)
    rw [hu'] at hs'
    exact hUV (eq_of_subset_of_card_le hs' (by rw [hu,hv]))
  have he' := F.side_support hxi' hs
  have hp' : p ∈ F.B (x+1) := by
    by_contra hn
    have h : F.B (x+1) ⊆ F.A x := by
      intro k hk
      have h' := F.mem_block.mp hi (F.B_left _ hk)
      rw [← hu'] at h'
      exact (mem_insert.mp h').resolve_left (fun e => hn (e ▸ hk))
    exact (F.contact.mp h).elim hxi (cyclic_step F.size x).2
  have hsub : F.B (x+1) ⊆ insert p (F.B x) := by
    intro k hk
    have h' := F.mem_block.mp hi (F.B_left _ hk)
    rw [← hu'] at h'
    rcases mem_insert.mp h' with e|e
    · exact mem_insert.mpr (Or.inl e)
    rw [← he']
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => hxi'.out (e ▸ F.B_left _ hk),e⟩)
  have htb : t ∈ F.B x := he' ▸ mem_erase.mpr ⟨hts,ht⟩
  have hpz : p ∈ F.A z := hz.kept (mem_erase.mpr ⟨fun e => hp (e.symm ▸ ht),hpi⟩)
  apply F.anti_conflict hoz how hp' hsub htb _ hpi hpz hpj
  intro k hk hn
  have hki := F.B_right x hk
  have hkj := hxj'.kept (mem_erase.mpr ⟨hn,F.B_left _ hk⟩)
  exact ⟨hki,hz.kept (mem_erase.mpr ⟨hn,hki⟩),hkj,hw.kept
    (mem_erase.mpr ⟨fun e => hxi'.out (e ▸ hki),hkj⟩)⟩

end Joint

end RankCompetition.NR01.Odd.Cubic
