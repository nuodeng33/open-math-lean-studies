import SymSixRepair

namespace SymCost
open Finset

variable {r D k : ℕ} {w : Common 6 3 r D k}

/-- The central-only exterior coefficient test, after using duality to
    move the exterior degree to its lower half. -/
structure Restricted (w : Common 6 3 r D k) : Prop where
  stable : Uniform w
  signs : ∀ i, Binary (w.row i)
  spectrum : ∀ L, r+1=4*L → #(population w Central)=20*L →
    (∀ i, Central (w.row i) ∨ Plain (w.row i)) →
      ∃ j, j≤k ∧ lowerHit L j

theorem no_other (hw : Uniform w) (hD : D≤14) : ∀ j, ¬Residual (w.row j) := by
  intro j h
  have hs := residual_size h (residual_orbit hw (mem_population.mpr h))
  have he := hs.trans (card_image_le.trans (card_le_univ _))
  rw [Fintype.card_fin] at he
  omega

theorem pure_cases (hw : Uniform w) (hD : D≤14) (he : #(population w Spike)=0) :
    ∀ j, Central (w.row j) ∨ Plain (w.row j) := by
  intro j
  by_cases h : Central (w.row j)
  · exact Or.inl h
  have hh : Single (w.row j) := by
    by_contra hs
    exact no_other hw hD j ⟨h,hs⟩
  refine Or.inr ?_
  by_contra hp
  have hm := mem_population.mpr (show Spike (w.row j) from ⟨hh,hp⟩)
  rw [card_eq_zero.mp he] at hm
  simp at hm

theorem small_pool (hw : Uniform w) (hb : ∀ j, Binary (w.row j)) (hD : D≤14)
    (he : #(population w Central)=0) (ho : r%2=1) :
    6*((r+1)/2)+2 ≤ D ∧ 3*r+2 ≤ k := by
  have hs : ∀ j, Single (w.row j) := by
    intro j
    by_contra hh
    refine no_other hw hD j ⟨?_,hh⟩
    intro h
    have hm := mem_population.mpr (show Central (w.row j) from h)
    rw [card_eq_zero.mp he] at hm
    simp at hm
  obtain ⟨h₁,h₂⟩ := site_floor hw hb hs ho
  obtain ⟨u,hL,hM,_⟩ := pool_bounds hw
  have hn : u.N=0 := by have := u.jump;have := u.size;omega
  have hu := u.basic
  omega

theorem class_one {w : Common 6 3 1 D k} (hw : Restricted w) :
    LexMin D k 8 5 := by
  unfold LexMin
  by_cases hD : D≤8
  · obtain ⟨u,hL,_⟩ := pool_bounds hw.stable
    have he : #(population w Central)=0 := by have := u.size;omega
    have hh := small_pool hw.stable hw.signs (by omega) he (by decide)
    omega
  · omega

theorem class_three {w : Common 6 3 3 D k} (hw : Restricted w) :
    LexMin D k 14 11 := by
  unfold LexMin
  by_cases hD : D≤14
  · obtain ⟨u,hL,hM,_⟩ := pool_bounds hw.stable
    have hs := u.size
    by_cases hc : #(population w Central)=0
    · have hh := small_pool hw.stable hw.signs hD hc (by decide)
      omega
    · obtain ⟨j,_,hj⟩ := hw.spectrum 1 rfl (by omega)
        (pure_cases hw.stable hD (by omega))
      exact (first_hole j hj).elim
  · omega

theorem class_seven {w : Common 6 3 7 D k} (hw : Restricted w) :
    LexMin D k 20 19 := by
  obtain ⟨u,_⟩ := pool_bounds hw.stable
  have hb := u.basic
  have hs := u.size
  have hj := u.jump
  refine ⟨by omega,?_⟩
  intro e
  subst D
  have hc := all_central (a:=1) hw.stable
  have hh : population w Central=univ := by
    apply eq_univ_of_forall
    exact fun i => mem_population.mpr (hc i)
  obtain ⟨j,hk,hm⟩ := hw.spectrum 2 rfl (by rw [hh,card_univ,Fintype.card_fin]) (fun j =>
    Or.inl (hc j))
  rw [second_hole] at hm
  omega

end SymCost
