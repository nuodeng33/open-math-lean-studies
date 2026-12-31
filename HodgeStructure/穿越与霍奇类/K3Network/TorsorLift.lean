import TorsorDescent

namespace TorsorSpace

variable {A : Type} [AddCommGroup A]

theorem lift_factors (H : AddSubgroup A) (n : ℕ) (hn : n ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → ∀ x : A, ∃ y, x - p • y ∈ H) :
    ∀ x : A, ∃ y, x - n • y ∈ H := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · intro x
      exact ⟨x,by simp [h1]⟩
    obtain ⟨p, hpp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k,hk⟩ := hd
    have hkn : k ≠ 0 := by intro he; rw [he,mul_zero] at hk; exact hn hk
    have hlt : k < n := by
      rw [hk]
      have he := Nat.mul_lt_mul_of_pos_right hpp.one_lt (Nat.pos_of_ne_zero hkn)
      simpa using he
    intro x
    obtain ⟨y,hy⟩ := hp p hpp ⟨k,hk⟩ x
    have hd' : k ∣ n := ⟨p,by rw [hk,mul_comm]⟩
    obtain ⟨z,hz⟩ := ih k hlt hkn (fun q hq d => hp q hq (d.trans hd')) y
    have he := H.add_mem hy (H.nsmul_mem hz p)
    rw [smul_sub, ← mul_smul, ← hk] at he
    refine ⟨z,?_⟩
    have hsum : x - n • z = x - p • y + (p • y - n • z) := by abel
    rw [hsum]
    exact he

theorem annihilated (H : AddSubgroup A) (n : ℕ) (hn : n ≠ 0)
    (hz : ∀ x : A, n • x = 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → ∀ x : A, ∃ y, x - p • y ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := lift_factors H n hn hp x
  rwa [hz y,sub_zero] at hy

variable {I J Γ G : Type} [Group Γ] [Group G] [Fintype J]
    [Nonempty I] [Fintype I] [DecidableEq I]

structure Layer (H : AddSubgroup A) (p : ℕ) [Fact p.Prime] (I J Γ G : Type)
    [Group Γ] [Group G] [Fintype J] [DecidableEq I] where
  D : Data p I J Γ G
  red : A → Block p I J
  units : MatrixUnits D
  indep : Independent D
  realize : ∀ g : Γ, D.rho g = 1 → ∀ v, D.c g = red v → ∃ y, v - p • y ∈ H
  localInput : LocalSystem D ⊕
      {z : Γ // (2 : ZMod p) ≠ 0 ∧
        (∀ g : Γ, Commute (D.rho z) (D.rho g)) ∧
        (∀ v, D.action (D.rho z) v = -v)}

theorem all_levels (H : AddSubgroup A) (n : ℕ) (hn : n ≠ 0)
    (hz : ∀ x : A, n • x = 0)
    (layers : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ n → @Layer A _ H p ⟨hp⟩ I J Γ G _ _ _ _) :
    H = ⊤ := by
  refine annihilated H n hn hz ?_
  intro p hp hd v
  let _ : Fact p.Prime := ⟨hp⟩
  let l := layers p hp hd
  have ht : ∀ u : Block p I J, ∃ g, l.D.rho g = 1 ∧ l.D.c g = u := by
    rcases l.localInput with loc | ⟨z,h2,hc,hm⟩
    · exact parabolic_full l.D l.units l.indep loc
    · exact odd_full l.D l.units l.indep h2 z hc hm
  obtain ⟨g,hg,he⟩ := ht (l.red v)
  exact l.realize g hg v he

end TorsorSpace
