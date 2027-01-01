import PgPacket

namespace Crown
open Equiv Equiv.Perm

variable {A B S : Type} [Group S]

def pool (G : Subgroup (Perm (A × B))) (π : S →* Perm A) (U : Finset A) :
    Subgroup S where
  carrier := {s | ∃ g ∈ G, Lifts (π s) g ∧ Rest g U}
  one_mem' := by
    refine ⟨1, G.one_mem, ?_, fun _ _ => rfl⟩
    rw [map_one]
    exact fun _ => rfl
  mul_mem' := by
    rintro s t ⟨g,hg,gs,gr⟩ ⟨h,hh,ht,hr⟩
    exact ⟨g*h, G.mul_mem hg hh, (map_mul π s t).symm ▸ gs.mul ht, gr.mul hr⟩
  inv_mem' := by
    rintro s ⟨g,hg,gs,gr⟩
    exact ⟨g⁻¹, G.inv_mem hg, (map_inv π s).symm ▸ gs.inv, gr.inv⟩

variable {G : Subgroup (Perm (A × B))} {π : S →* Perm A}

theorem pool_normal {U : Finset A}
    (hU : ∀ i ∈ U, ∀ s, π s i = i)
    (ht : ∀ s, ∃ g ∈ G, Lifts (π s) g) :
    (pool G π U).Normal := by
  constructor
  rintro s ⟨g,hg,gs,gr⟩ t
  obtain ⟨f,hf,ft⟩ := ht t
  refine ⟨f*g*f⁻¹, G.mul_mem (G.mul_mem hf hg) (G.inv_mem hf), ?_, ?_⟩
  · rw [map_mul,map_mul,map_inv]
    exact (ft.mul gs).mul ft.inv
  · intro x hx
    have h : (f⁻¹ x).1 ∈ U := by
      rw [ft.inv, ← map_inv, hU _ hx]
      exact hx
    rw [Perm.mul_apply, Perm.mul_apply, gr _ h]
    simp

variable [DecidableEq A] [Fintype S] [DecidableEq B] [Fintype B]

theorem outside_step {U : Finset A} {i : A}
    (hU : ∀ s, ∃ g ∈ G, Lifts (π s) g ∧ Rest g U)
    (hi : ∀ s, π s i = i)
    (hs : Fintype.card (Perm B) < Fintype.card S) :
    pool G π (insert i U) ≠ ⊥ := by
  choose g hg ht hr using hU
  obtain ⟨s,t,hne,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun s => ferry (ht s) i) hs
  intro bad
  have hm : t⁻¹ * s ∈ pool G π (insert i U) := by
    refine ⟨(g t)⁻¹ * g s, G.mul_mem (G.inv_mem (hg t)) (hg s), ?_, ?_⟩
    · rw [map_mul, map_inv]
      exact (ht t).inv.mul (ht s)
    · rintro ⟨j,b⟩ hj
      rcases Finset.mem_insert.mp hj with h|h
      · change j = i at h
        subst j
        rw [Perm.mul_apply]
        have hx : g s (i,b) = g t (i,b) := by
          rw [lift_at (ht s), lift_at (ht t), hi s, hi t, heq]
        simp [hx]
      exact ((hr t).inv.mul (hr s)) _ h
  rw [bad,Subgroup.mem_bot,inv_mul_eq_one] at hm
  exact hne hm.symm

end Crown
