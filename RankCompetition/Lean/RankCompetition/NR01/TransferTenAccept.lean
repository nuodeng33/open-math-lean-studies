module

public import RankCompetition.NR01.TransferTenPaths
public import RankCompetition.NR01.TransferTenRank
public import RankCompetition.NR01.TransferTenStream
public import RankCompetition.NR01.TransferTenReal

/-! The terminal stream tests retain every removed family
satisfying the cap conditions at the two possible sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p : ℕ} {S : Finset Ix} {f : ℕ → Layer}

lemma Verified.accept40 (h : Verified p f) (hp : Board p) (hn : Narrow (family p S))
    (hs : 4 ≤ S.card) (hu : S.card ≤ 10) (hl : (lower (family p S) 1).card = 8) :
    code S ∈ candidates p 40 := by
  have hk : Capacity (family p S) := by
    simp only [Capacity,hl,family_card hp]
    omega
  obtain ⟨i,g⟩ := h.reach hp hn (card_pos.mp (by omega : 0 < S.card)) hk
  have hh := (g.labels_test (by decide : 8 < 16)).mpr hl
  have hm := send_mem (p := p) (F := 40) (k := S.card) (h.small _ hs hu) g.bound hh
  rwa [g.read] at hm

lemma Verified.accept42 (h : Verified p f) (hp : Board p) (hn : Narrow (family p S))
    (hs : 5 ≤ S.card) (hu : S.card ≤ 9) (hl : (lower (family p S) 1).card = 9)
    (hm : ∀ j : Fin 9, 12 + S.card ≤ CapGeometry.frequency (maskSets p (code S)) j.castSucc) :
    code S ∈ candidates p 42 := by
  have hk : Capacity (family p S) := by
    simp only [Capacity,hl,family_card hp]
    omega
  obtain ⟨i,g⟩ := h.reach hp hn (card_pos.mp (by omega : 0 < S.card)) hk
  have hh : onBit (keep42 (fields p) (f S.card) S.card) i := by
    rw [keep42,on_and,g.labels_test (by decide : 9 < 16),on_every g.bound]
    refine ⟨hl,fun u hu' => ?_⟩
    obtain ⟨j,rfl⟩ := of_label hu'
    rw [rise_iff g.bound (by decide : 10 < 32) (by omega)
      (fun k _ => freq_safe _ _ _ _),g.frequency]
    exact hm _
  have hv := send_mem (p := p) (F := 42) (k := S.card) (h.large _ hs hu) g.bound hh
  rwa [g.read] at hv

lemma swept_of_narrow {A : NineSets} (h : Narrow A) : Swept A := by
  induction h with
  | empty => exact .empty
  | add _ hx hn hb _ ih => exact .add ih hx hn hb

lemma certified_cap {p : Fin 276} {S : Finset (Seat p)} {F : ℕ}
    (h : Certified p.val) (hp : Board p.val) (ha : Allowed F p S) :
    maskOf S ∈ candidates p.val F := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨T,hc,he,ht⟩ := converted (S := S) hp.small
  have hn : Narrow (family p.val T) := he.symm ▸ ha.steps
  have hs := ha.size
  rw [← ht]
  rcases ha.counts with ⟨hF,hx,hl⟩|⟨hF,hx,hl⟩
  · rw [hF]
    exact hf.accept40 hp hn (by omega) (by omega) (by rw [he,hl])
  have hc' : 5 ≤ T.card := by
    have hne : (family p.val T).Nonempty := (card_pos.mp (by omega : 0 < T.card)).image _
    have hh := ((swept_of_narrow hn).bounds hne).1
    rw [family_card hp,he] at hh
    omega
  rw [hF]
  refine hf.accept42 hp hn hc' (by omega) (by rw [he,hl]) ?_
  intro j
  rw [ht,maskSets_eq hp.small]
  have hf' := ha.form
  have hh := ha.least hF j.castSucc
  omega
end RankCompetition.NR01.Odd.Ten.Fast
