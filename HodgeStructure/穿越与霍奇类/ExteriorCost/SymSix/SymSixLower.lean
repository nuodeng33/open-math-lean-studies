import SymSixCosts

namespace SymCost
open Finset

structure SixBounds (r D k : ℕ) where
  L : ℕ
  M : ℕ
  N : ℕ
  size : 20*L+12*M+N ≤ 2*D
  jump : N=0 ∨ 30≤N
  basic : 120*r ≤ 480*L+240*M+20*N
  small : N≤32 → 120*r ≤ 480*L+240*M+16*N
  grade : 360*r ≤ 80*k+(640*L+240*M+32*N)

variable {r D k a : ℕ} {w : Common 6 3 r D k}

theorem pool_bounds (hw : Uniform w) :
    ∃ u : SixBounds r D k, 20*u.L=#(population w Central) ∧
      12*u.M=#(population w Spike) ∧ u.N=#(population w Residual) := by
  obtain ⟨L,hL⟩ := centre_count hw
  obtain ⟨M,hM⟩ := spike_count hw
  have hs := part_size w
  have hb := basic_charge w
  have hl := little_charge hw
  have hg := grade_charge w
  rw [hL,hM] at hs hb hl hg
  have hj : #(population w Residual)=0 ∨ 30≤#(population w Residual) := by
    by_cases e : #(population w Residual)=0
    · exact Or.inl e
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    exact Or.inr ((residual_size (mem_population.mp hi) (residual_orbit hw hi)).trans card_image_le)
  exact ⟨⟨L,M,#(population w Residual),hs,hj,by omega,by intro h;have := hl h;omega,
    by omega⟩,hL.symm,hM.symm,rfl⟩

def LexMin (D k m n : ℕ) : Prop := m≤D ∧ (D=m → n≤k)

theorem floor_zero (u : SixBounds (4*a) D k) :
    LexMin D k (10*a) (10*a) := by
  have h₁ := u.size
  have h₂ := u.basic
  have h₃ := u.grade
  unfold LexMin
  omega

theorem floor_one (u : SixBounds (4*a+1) D k) (ho : k%2=1) :
    LexMin D k (10*a+6) (10*a+3) := by
  have h₁ := u.size
  have h₂ := u.basic
  have h₃ := u.grade
  have h₄ := u.jump
  unfold LexMin
  by_cases h : D≤10*a+6
  · have h₅ := u.small (by omega)
    have he : u.L=a := by
      by_contra! hn
      have hi : u.L+1=a := by omega
      rcases h₄ with hz|hz
      · have hh : u.M ≤ 2 := by omega
        omega
      · have hh : u.M = 0 := by omega
        omega
    omega
  · omega

theorem floor_two (u : SixBounds (4*a+2) D k) :
    LexMin D k (10*a+6) (10*a+6) := by
  have h₁ := u.size
  have h₂ := u.basic
  have h₃ := u.grade
  have h₄ := u.jump
  unfold LexMin
  by_cases h : D≤10*a+6
  · have he : u.L=a := by omega
    omega
  · omega

theorem floor_three (u : SixBounds (4*a+3) D k) (ho : k%2=1) :
    LexMin D k (10*a+10) (10*a+7) := by
  have h₁ := u.size
  have h₂ := u.basic
  have h₃ := u.grade
  have h₄ := u.jump
  unfold LexMin
  omega

theorem common_zero {w : Common 6 3 (4*a) D k} (hw : Uniform w) :
    LexMin D k (10*a) (10*a) := by
  obtain ⟨u,_⟩ := pool_bounds hw
  exact floor_zero u

theorem common_one {w : Common 6 3 (4*a+1) D k} (hw : Uniform w) (ho : k%2=1) :
    LexMin D k (10*a+6) (10*a+3) := by
  obtain ⟨u,_⟩ := pool_bounds hw
  exact floor_one u ho

theorem common_two {w : Common 6 3 (4*a+2) D k} (hw : Uniform w) :
    LexMin D k (10*a+6) (10*a+6) := by
  obtain ⟨u,_⟩ := pool_bounds hw
  exact floor_two u

theorem common_three {w : Common 6 3 (4*a+3) D k} (hw : Uniform w) (ho : k%2=1) :
    LexMin D k (10*a+10) (10*a+7) := by
  obtain ⟨u,_⟩ := pool_bounds hw
  exact floor_three u ho

theorem all_central {w : Common 6 3 (4*a+3) (10*a+10) k} (hw : Uniform w) :
    ∀ j, Central (w.row j) := by
  obtain ⟨u,hu,_⟩ := pool_bounds hw
  have h₁ := u.size
  have h₂ := u.basic
  have h₄ := u.jump
  have he : population w Central=univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]
      omega)
  intro j
  exact mem_population.mp (by rw [he];exact mem_univ _)

end SymCost
