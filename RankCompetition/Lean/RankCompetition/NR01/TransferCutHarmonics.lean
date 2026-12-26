module

public import RankCompetition.NR01.TransferCutShape

/-! Three vanishing positions determine a harmonic completely.
The same argument bounds the dimension of any harmonic subspace
with prescribed common zeros. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ} {W : Finset (Fin n)}

lemma wave_three (hn : 3 ≤ n) {v} (hv : v ∈ hull n) (hw : 3 ≤ W.card)
    (hz : ∀ i ∈ W, v i = 0) : v = 0 := by
  obtain ⟨S,hs,hc⟩ := le_card_iff_exists_subset_card.mp hw
  let t := S.orderEmbOfFin hc
  have h (i : Fin 3) : v (t i) = 0 := hz _ (hs (S.orderEmbOfFin_mem hc i))
  have ho := orient_pos hn (t.strictMono (by decide : (0 : Fin 3) < 1))
    (t.strictMono (by decide : (1 : Fin 3) < 2))
  ext j
  have he := (wave_columns hv hn).expand (t 0) (t 1) (t 2) j
  rw [h,h,h,mul_zero,mul_zero,mul_zero,sub_zero,add_zero,zero_sub,neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left ho.ne'

lemma wave_dimension (hn : 3 ≤ n) {L : Submodule ℝ (Fin n → ℝ)} (hl : L ≤ hull n)
    (hz : ∀ v ∈ L, ∀ i ∈ W, v i = 0) : finrank ℝ L ≤ 3-W.card := by
  have hcard : 3-W.card ≤ Wᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨T,ht,hc⟩ := le_card_iff_exists_subset_card.mp hcard
  have hd : Disjoint W T := disjoint_left.mpr
    (fun _ hi hj => mem_compl.mp (ht hj) hi)
  have hw : 3 ≤ (W ∪ T).card := by rw [card_union_of_disjoint hd,hc];omega
  have he : Determines L T := by
    intro v hv ht
    exact wave_three hn (hl hv) hw fun i hi =>
      (mem_union.mp hi).elim (hz _ hv i) (ht i)
  have hu := LinearMap.finrank_le_finrank_of_injective he.inj
  simpa only [finrank_pi,Fintype.card_coe,hc] using hu

def absent (p : Pair n r) (B : Finset (Fin r)) :=
  univ.filter fun j => ∀ k ∈ B, p.H j k = 0

lemma absent_zero (p : Pair n r) (B : Finset (Fin r))
    {v} (hv : v ∈ rows p B) (i) (hi : i ∈ absent p B) : v i = 0 := by
  let e : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have ht : rows p B ≤ e.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change partialRow p B j i = 0
    rw [partialRow,Finset.sum_apply]
    exact sum_eq_zero fun k hk => by simp [(mem_filter.mp hi).2 k hk]
  exact LinearMap.mem_ker.mp (ht hv)

theorem section_zero_bound (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n) :
    finrank ℝ (sectionSpace p B) ≤ 3-(absent p B).card := by
  apply wave_dimension hn inf_le_left
  exact fun _ hv => absent_zero p B hv.2

end RankCompetition.NR01.Transfer.Cuts
