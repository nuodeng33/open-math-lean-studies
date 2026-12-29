module

public import RankCompetition.TR05.JetDuoOverlapRank

/-!
Both the disjoint placement and the overlapping placement support the remaining radial lists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable [Fintype I] {D : Data I} (H : D.Valid a b r) (ha : 2 ≤ a) (hab : a ≤ b)
include H ha hab

omit ha in
theorem active_rank (k : I) {i j : I} {z : Key I → Seed (Fin a) (Fin b)}
    (ha' : 0 < a) (hb' : 0 < b) (hi : i = D.link k) (hj : j = D.second k)
    (hz : D.Chosen z j (early ha' 0) (early hb' 0))
    (hx : D.Chosen z i (early ha' (D.size j)) (early hb' (D.size j)))
    (hy : z (Q k) = sample (late ha') (late hb') (D.l k)) :
    D.used a b j + (D.size i + D.first i) + (D.l k + D.last k) ≤ finrank ℝ (D.least z j) := by
  have h := D.smallest z j
  have hf : D.f i = j := by rw [hi,hj];rfl
  have hw : D.size i + D.size j ≤ a := by rw [← hf];exact H.widths i
  rcases H.fit k with ⟨hu,hv⟩ | ho
  case inr =>
    rw [← hj,← hi] at ho
    exact active_overlap hab hf hj (H.pos i).1 (H.pos k).2 (by omega) ho hz hx hy
  rw [← hj] at hu
  rw [← hj,← hi] at hv
  have h₀ := axes_stock (early_distinct (ha:=ha') (o:=0) (p:=D.size j) (by omega))
    (early_distinct (ha:=hb') (o:=0) (p:=D.size j) (by omega))
    (h.ownX hz) (h.ownY hz)
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have h₁ := h.received hx hf (H.pos i).1 (early_distinct (by omega)) (early_distinct (by omega))
  have h₂ := h.small hy hj.symm (H.pos k).2 (late_distinct (by omega)) (late_distinct (by omega))
  have h₃ := h₀.join h₁ (own_main hab (by omega))
  refine (h₃.join h₂ ?_).rank
  rintro x y (e|e) h'
  · exact own_side hab (by omega) x y e h'
  exact opposite (by omega) e.2 h'.2

theorem local_bound (k : I) :
    ∃ z : Key I → Seed (Fin a) (Fin b),
      D.charge a b r k ≤ finrank ℝ (D.least z (D.second k)) := by
  have hp : 0 < a := by omega
  have hq : 0 < b := by omega
  let i := D.link k
  let j := D.second k
  have hi : i ≠ j := (H.different i).symm
  have hk : k ≠ j := (H.cycle k).symm
  have hki : k ≠ i := (H.partners k).symm
  obtain ⟨hz,hx,hy,h₀⟩ := D.setup_mem i j k hp hq hk hi hki
  have h₁ := active_rank H hab k hp hq rfl rfl hz hx hy
  have he := count_active H i j k hk hi hki
  have ht : D.used a b j + (D.size i + D.first i) + (D.l k + D.last k) +
      ∑ u ∈ (active i j k)ᶜ, D.len u = D.charge a b r k := by
    change _ = D.used a b j + (r-D.size j) + D.first i + D.last k
    omega
  obtain ⟨t,hv,_⟩ := D.fill _ (active i j k)ᶜ (fun i hi => h₀ i (mem_compl.mp hi)) h₁
    (by rw [Fintype.card_fin,Fintype.card_fin,ht];exact charge_le H k)
  exact ⟨t,ht.ge.trans hv⟩

end Data

end Duo

end RankCompetition.TR05.Jet
