import Mathlib.GroupTheory.Sylow

namespace OddSource

open MulAction

theorem restrict_orbit {G I : Type*} [Group G] [Finite G] [Finite I]
    [MulAction G I] [IsPretransitive G I] (P : Subgroup G) (i : I)
    (h : (Nat.card I).Coprime P.index) : orbit P i = Set.univ := by
  have hle : (stabilizer P i).map P.subtype ≤ stabilizer G i := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  have dvd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_map_subtype, index_stabilizer, orbit_eq_univ,
    Set.ncard_univ, index_stabilizer] at dvd
  have hpos : 0 < (orbit P i).ncard := by
    have : Nonempty ↥(orbit P i) := ⟨⟨i, mem_orbit_self i⟩⟩
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_pos
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ]; exact Nat.le_of_dvd hpos (h.dvd_of_dvd_mul_right dvd))

theorem transitive_sylow {G I : Type*} [Group G] [Finite G] [Finite I]
    [MulAction G I] [IsPretransitive G I] {p a : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hd : Nat.card I = p ^ a) : IsPretransitive P.toSubgroup I := by
  have hc : (Nat.card I).Coprime P.index := by
    rw [hd]
    exact (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm
  constructor
  intro i j
  apply mem_orbit_iff.mp
  rw [restrict_orbit P.toSubgroup i hc]
  exact Set.mem_univ j

end OddSource
