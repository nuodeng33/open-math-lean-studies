module

public import RankCompetition.NR01.ShadowArms

/-!
# Distinct triples cannot share an endpoint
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

variable {p q : Fin r} {U V : Finset (Fin r)}

theorem side_support (h : F.Push U s x (x+1)) (hs : s ∈ F.A x) :
    (F.A x).erase s = F.B x := by
  symm
  apply eq_of_subset_of_card_le
  · intro k hk
    exact mem_erase.mpr ⟨fun e => h.out (e ▸ F.B_right x hk),F.B_left x hk⟩
  have := F.B_size x
  have := card_erase_add_one hs
  rw [F.cols.1] at this
  omega

theorem crossing_windows (hc : Nat.Coprime 3 n) (hsize : 2*(d+1) < n)
    (hu : U.card = d+1) (hv : V.card = d+1)
    (hU : F.block U = {x+1-1,x+1,x+1+1}) (hV : F.block V = {x-1-1,x-1,x-1+1})
    (hUV : U ≠ V) : False := by
  have hxU : x ∈ F.block U := by rw [hU,add_sub_cancel_right];simp
  have hxV : x ∈ F.block V := by rw [hV,sub_add_cancel];simp
  have hi : x+1 ∈ F.block U := by rw [hU];simp
  have hj : x-1 ∈ F.block V := by rw [hV];simp
  have hxi := (cyclic_step F.size x).1
  have hxj : x ≠ x-1 := fun e => hxi ((congrArg (· + 1) e).trans (sub_add_cancel _ _)).symm
  have hij : x+1 ≠ x-1 := by
    intro e
    have he := congrArg (·+1) e
    rw [sub_add_cancel] at he
    exact (cyclic_step F.size x).2 he.symm
  obtain ⟨t,ht,z,hxj',hz,hoz⟩ := F.antipodal_push hc hsize hu hU hxU hxi hxj
    (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨s,hs,w,hxi',hw,how⟩ := F.antipodal_push hc hsize hv hV hxV hxj hxi
    (Or.inl ⟨rfl,rfl⟩)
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
