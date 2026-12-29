module

public import RankCompetition.TR05.JetMaxOrder
public import RankCompetition.TR05.JetSingleStep

/-!
Ordinary tangent independence on a complement of arbitrary order and unequal sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace MaxAxis
open Plane
variable {d N r m : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

structure FitsAt (p : Full n) (S : Finset (Fin d)) (N m : ℕ) : Prop where
  buffer : Buffer N (∑ i ∈ S, (n i-1)) (∏ i ∈ S, n i) m
  ordinary : ∀ r, 0 < r → (r-1)*(N+∑ i ∈ S, (n i-1)) < ∏ i ∈ S, n i →
    Ordinary (chart p S) r

theorem core (p : Full n) (hn : ∀ i, 2 ≤ n i) (hN : 5 ≤ N) (hs : S.card = 3)
    (hw : ∀ i ∈ S, n i ≤ N) (hm : ∀ i ∈ S, m ≤ n i) : FitsAt p S N m := by
  obtain ⟨T,hab,hbc⟩ := order n hs
  have ha := hn T.x
  have hz := hw T.z T.z.property
  obtain ⟨he,hf⟩ := three_dims n T
  constructor
  · rw [he,hf]
    exact (box ha hab hbc hz hN).shrink (hm T.x T.x.property)
  intro r hr h
  rw [he,hf] at h
  let D := n T.z+((n T.x-1)+(n T.y-1)+(n T.z-1))
  have hw' : (r-1)*D < n T.x*n T.y*n T.z :=
    (Nat.mul_le_mul_left _ (by dsimp [D];omega)).trans_lt h
  exact three_ordinary p hn T (triple ha hab hbc (by omega) hr hw')

theorem complement (p : Full n) (hn : ∀ i, 2 ≤ n i) (hN : 5 ≤ N) (hs : 3 ≤ S.card)
    (hw : ∀ i ∈ S, n i ≤ N) (hm : ∀ i ∈ S, m ≤ n i) : FitsAt p S N m := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases h₃ : S.card = 3
    · exact core p hn hN h₃ hw hm
    obtain ⟨i,hi,hit⟩ := exists_min_image S n (card_pos.mp (by omega))
    have hb := hn i
    have hc : 3 ≤ (S.erase i).card := by rw [card_erase_of_mem hi];omega
    have u := ih (S.erase i) (erase_ssubset hi) hc
      (fun j hj => hw j (mem_of_mem_erase hj)) (fun j hj => hit j (mem_of_mem_erase hj))
    have he : (∑ j ∈ S, (n j-1)) = (n i-1) + ∑ j ∈ S.erase i, (n j-1) :=
      (add_sum_erase _ _ hi).symm
    have hf : (∏ j ∈ S, n j) = n i * ∏ j ∈ S.erase i, n j := (mul_prod_erase _ _ hi).symm
    constructor
    · rw [he,hf]
      have hh : 3 ≤ ∑ j ∈ S.erase i, (n j-1) := by
        have h : (∑ _j ∈ S.erase i, 1 : ℕ) ≤ ∑ j ∈ S.erase i, (n j-1) :=
          sum_le_sum (fun j _ => by have := hn j;omega)
        simpa using hc.trans (by simpa using h)
      exact (u.buffer.lift hh hb).shrink (hm i hi)
    intro r hr h
    rw [he,hf] at h
    obtain ⟨k,hk,ha,h₁,h₂⟩ := u.buffer.split hN hb hr h
    have h' := ordinary_step p (notMem_erase i S) (by omega) ha (u.ordinary k hk h₁) h₂
    rwa [insert_erase hi] at h'

end MaxAxis

end RankCompetition.TR05.Jet
