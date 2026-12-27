module

public import RankCompetition.NR01.CapPieces
public import RankCompetition.NR01.CapOrder40
public import RankCompetition.NR01.GaleTenOrder40

/-!
Kernel-certified disjunctions imply simultaneous exclusion for 39 and 40. The stronger angle conditions are retained in the reduction for families with two hidden vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Slice CapGeometry
variable {p w : ℕ}

theorem bit_witness {odd : Bool} (hc : CompleteRow p odd) (hw : w ∈ candidates p 40) :
    ∃ t, BitRow (blocks p 40) w t ∧ ∃ q,
      hit t (claim ((if odd then joint else conflict) p (blocks p 40)) q) := by
  obtain ⟨t,_,ht⟩ := bitrow_of_mem (w:=w) hc.1 hw
  exact ⟨t,ht,hc.2 t ht.active⟩

theorem from39 (hc : CompleteRow p true) : Fewer p := by
  intro w hw hs ha H h
  obtain ⟨i,hi,q,hq⟩ := bit_witness hc hw
  obtain ⟨X,rfl⟩ := card_eq_one.mp (show H.card = 1 by have := h.size; omega)
  exact joint_excludes hi ha h _ _ _ _ hq

theorem from40 (hc : CompleteRow p false) : FullOrder p := by
  intro w hw hs ha H h
  obtain ⟨i,hi,q,hq⟩ := bit_witness hc hw
  have he : H = ∅ := card_eq_zero.mp (by have := h.size; omega)
  subst H
  exact conflict_excludes hi ha h _ _ _ _ hq

def Gone (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, lo ≤ p → p < hi → Fewer p ∧ FullOrder p

theorem Gone.of_checks (h₁ : CompleteRow p true) (h₂ : CompleteRow p false) :
    Gone p (p+1) := by
  intro i hi hj
  obtain rfl : i = p := by omega
  exact ⟨from39 h₁,from40 h₂⟩

theorem Gone.join {a b c : ℕ} (x : Gone a b) (y : Gone b c) : Gone a c :=
  fun p hp hl => (lt_or_ge p b).elim (fun h => x p hp h) fun h => y p h hl

theorem reduce40_angles (h : Factors (slack 40) 10) :
    ∃ (F : ℕ) (p : Fin 276) (S : Finset (Seat p)) (H : Family) (u : Face → Fin 40),
      Allowed F p S ∧ (maskSets p.val (maskOf S)).card = F ∧
      Frame (maskSets p.val (maskOf S)) ∧ Forty.Evidence (maskSets p.val (maskOf S)) H u := by
  obtain ⟨C⟩ := scene (by decide : 39 ≤ 40) h
  have he := (by decide : 39 ≤ 40).trans C.enough
  obtain ⟨π,p,S,he',hs⟩ := capped C.generic C.pos C.no_ray C.dim he
  obtain ⟨H,u,hH⟩ := C.rules40 π fun i => (by decide : 12 ≤ 14).trans
    (large C.generic C.pos C.no_ray C.dim he i)
  refine ⟨_,p,S,H,u,hs,?_⟩
  rw [← he']
  exact ⟨C.family_size π,frame C π,hH⟩

end RankCompetition.NR01.Odd.Ten.Verify
