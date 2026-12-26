module

public import RankCompetition.NR01.TransferCutMinimal

/-! Decomposition of each partial row space into directions
inside and outside the polygon column space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ}

def sectionSpace (p : Pair n r) (B : Finset (Fin r)) := hull n ⊓ rows p B

lemma row_parts (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n) :
    finrank ℝ (sectionSpace p B) + finrank ℝ (extra p B) = rowRank p B := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (hull n) (rows p B)
  rw [joint_eq,extra_dim p B hn,Gon.hull_dim hn] at he
  unfold sectionSpace rowRank
  omega

lemma inside_pos (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hm : Exact n r) (hb : 3 ≤ B.card) (hc : overlap p B ≤ 2) :
    0 < finrank ℝ (sectionSpace p B) := by
  have hh := row_parts p B hn
  have ht := extra_dim_le p B
  have hu := rank_three p B hm hb
  omega

lemma rank_three_section (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hm : Exact n r) (hb : 3 ≤ B.card) (hc : overlap p B ≤ 2) :
    1 ≤ finrank ℝ (hull n ⊓ blockSpan p.flip B : Submodule ℝ (Fin n → ℝ)) :=
  (inside_pos p B hn hm hb hc).trans_le
    (Submodule.finrank_mono (inf_le_inf le_rfl (rows_le p B)))

variable [NeZero n]

theorem tight_shared (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (hc : overlap p B ≤ 2) :
    extra p B = shared p.flip B ∧ shared p.flip B = common p B ∧
    finrank ℝ (extra p B) = 2 := by
  have h₁ := forced_extra p B hn hr ha hb
  have h₂ := extra_le_mutual p B
  have h₃ : shared p.flip B ≤ common p B := mutual_le p.flip B
  have h₄ := Submodule.finrank_mono h₂
  have h₅ := Submodule.finrank_mono h₃
  change finrank ℝ (common p B) ≤ 2 at hc
  exact ⟨Submodule.eq_of_le_of_finrank_le h₂ (by omega),
    Submodule.eq_of_le_of_finrank_le h₃ (by omega),by omega⟩

theorem tight_components (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (hc : overlap p B ≤ 2) :
    finrank ℝ (sectionSpace p B) + 2 = rowRank p B := by
  rw [← (tight_shared p B hn hr ha hb hc).2.2]
  exact row_parts p B hn

theorem tight_intersection (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (hc : overlap p.flip B ≤ 2) :
    hull n ⊓ blockSpan p.flip B = sectionSpace p B := by
  have he : rows p B ⊓ rows p Bᶜ = common p.flip B :=
    (tight_shared p.flip B hn hr ha hb hc).2.1
  refine le_antisymm ?_ (inf_le_inf le_rfl (rows_le p B))
  intro x hx
  obtain ⟨hy,hz⟩ := Submodule.mem_inf.mp hx
  refine ⟨hy,?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (hull_inside p B hy)
  have hv' : v ∈ common p.flip B := by
    refine ⟨?_,rows_le _ _ hv⟩
    exact ((blockSpan p.flip B).add_mem_iff_right (rows_le _ _ hu)).mp hz
  rw [← he] at hv'
  exact (rows p B).add_mem hu hv'.1

end RankCompetition.NR01.Transfer.Cuts
