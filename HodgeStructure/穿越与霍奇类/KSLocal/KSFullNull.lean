import KSFullChains

namespace KSKoszul
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f g : R × R}

def nullOne (R : Type*) [CommRing R] [Module R M] [Module R N]
    (d : M → M) (e : N → N) (a : M → N) :=
  ∃ H : M →ₗ[R] N, ∀ x, a x = e (H x) - H (d x)

theorem nullCombined (d : M → M) (e : N → N) (a : M → N)
    (hd : ∀ x, combined f g (d x)) (he : ∀ y, combined f g (e y))
    (h : nullOne R d e a) (x : M) : combined f g (a x) := by
  obtain ⟨H,r⟩ := h
  rw [r]
  exact combinedSub (he _) (combinedMap H (hd x))

theorem Dpair (f : R × R) (x : Box M) : ideal f (D f x) := by
  refine ⟨![0,0,-x 0,-x 1],![0,x 0,0,-x 2],?_⟩
  funext i
  fin_cases i <;> simp [D,sub_eq_add_neg]

theorem flat (f g : R × R) (i : Bool) (x : Box M) :
    combined f g (D (if i then g else f) x) := by
  cases i
  · obtain ⟨u,v,e⟩ := Dpair f x
    exact ⟨u,v,0,0,by simpa using e⟩
  · obtain ⟨u,v,e⟩ := Dpair g x
    exact ⟨0,0,u,v,by simpa using e⟩

theorem complexFlat (f g : R × R) (x : Both M) : combined f g (product f g x) := by
  have c (i : Fin 4) : combined f g (D g (x i)) := flat f g true _
  have l (u v : Box M) : combined f g (f.1 • u + f.2 • v) := ⟨u,v,0,0,by simp⟩
  rw [combinedPi]
  intro i
  fin_cases i
  · change combined f g (-D g (x 0))
    rw [←zero_sub]
    exact combinedSub (combinedZero _ _) (c 0)
  · change combined f g (-(f.2 • x 0) + D g (x 1))
    exact combinedAdd ⟨0,-x 0,0,0,by simp⟩ (c 1)
  · change combined f g (f.1 • x 0 + D g (x 2))
    exact combinedAdd ⟨x 0,0,0,0,by simp⟩ (c 2)
  · change combined f g (f.1 • x 1 + f.2 • x 2 - D g (x 3))
    exact combinedSub (l _ _) (c 3)

end KSKoszul
