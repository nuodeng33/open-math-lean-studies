import CubeTree

namespace SpinCube

theorem larger {a b : Subset 9} (h : covers 9 a b)
    (hs : 258 ≤ size 9 a) :
    384 ≤ size 9 b := by
  have hh := nine h
  unfold env9 at hh
  omega

theorem estimate {a b c d : Subset 9} (h : covers 9 a b) (k : covers 9 c d)
    (ha : 129 ≤ size 9 a) (hac : size 9 a ≤ size 9 c)
    (hs : 387 ≤ size 9 a + size 9 c) :
    638 ≤ size 9 b + size 9 d := by
  by_cases h₁ : 256 ≤ size 9 a
  · have := large h h₁
    have := large k (by omega)
    omega
  have hb := central h ha (by omega)
  by_cases h₂ : 256 ≤ size 9 c
  · have hd := large k h₂
    by_cases h₃ : 130 ≤ size 9 a
    · omega
    have hd' := larger k (by omega)
    omega
  have hd := central k (by omega) (by omega)
  omega

theorem two {a b c d : Subset 9} (h : covers 9 a b) (k : covers 9 c d)
    (ha : 129 ≤ size 9 a) (hc : 129 ≤ size 9 c)
    (hs : 387 ≤ size 9 a + size 9 c) :
    638 ≤ size 9 b + size 9 d := by
  rcases le_total (size 9 a) (size 9 c) with h₁ | h₁
  · exact estimate h k ha h₁ hs
  · rw [Nat.add_comm]
    exact estimate k h hc h₁ (by omega)

theorem prefix_cut {p : ℕ} {xs : List ℕ}
    (total : 129 ≤ p + xs.sum)
    (small : ∀ c ∈ xs, c ≤ 128) (hp : p ≤ 256) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ 129 ≤ p + ys.sum ∧ p + ys.sum ≤ 256 := by
  induction xs generalizing p with
  | nil => exact ⟨[],List.Sublist.refl _,total,by simpa using hp⟩
  | cons x xs ih =>
    by_cases h : 129 ≤ p
    · exact ⟨[],List.nil_sublist _,by simpa using h,by simpa using hp⟩
    have hx : x ≤ 128 := small x (by simp)
    rw [List.sum_cons] at total
    obtain ⟨ys,hy,a,b⟩ := ih (p := p+x) (by omega)
      (fun c hc => small c (List.mem_cons_of_mem x hc)) (by omega)
    exact ⟨x::ys,hy.cons_cons x,by rw [List.sum_cons]; omega,by rw [List.sum_cons]; omega⟩

theorem grouping {p : ℕ} {xs : List ℕ}
    (total : 387 ≤ 2*p + xs.sum)
    (small : ∀ c ∈ xs, 2*(p+c) ≤ 2*p + xs.sum) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ 129 ≤ p + ys.sum ∧ p + ys.sum + 129 ≤ 2*p + xs.sum := by
  by_cases h : 129 ≤ p
  · exact ⟨[],List.nil_sublist _,by simpa using h,by rw [List.sum_nil]; omega⟩
  by_cases h₁ : ∀ c ∈ xs, c ≤ 128
  · obtain ⟨ys,hy,ha,hb⟩ := prefix_cut (p := p) (by omega) h₁ (by omega)
    exact ⟨ys,hy,ha,by omega⟩
  push Not at h₁
  obtain ⟨x,hx,h₁⟩ := h₁
  have hs := small x hx
  exact ⟨[x],List.singleton_sublist.mpr hx,by simp; omega,by simp; omega⟩

end SpinCube
