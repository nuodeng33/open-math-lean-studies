import JpReading

noncomputable section

open Finset Classical
namespace Jump

variable {d N : ℕ}

def Stamp.point (t : G) (c : Stamp d N) : ℤ :=
  let diff : ℤ := (if t = c.p • c.a then 1 else 0) -
                  (if c.p • t = c.p • c.a then 1 else 0)
  if c.dir then diff else -diff

theorem eval_list (l : List (Stamp d N)) (t : G) :
    (l.map (Stamp.point t)).sum = (l.map Stamp.tag).sum t := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h : Stamp.point t c = c.tag t := by
      unfold Stamp.point Stamp.tag
      cases c.dir <;> simp [dist_at c.prime]
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Pi.add_apply,h,ih]

theorem all_lengths (n : Fin N → ℕ) (x : Fin N → G) (sgn : Fin N → ℤ)
    (pn : ∀ i, 0 < n i) (dx : ∀ i, d • x i = 0) (unit : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (jump : ∀ t : G, (∑ i, if n i • t = x i then sgn i else 0) = 0) :
    ∃ l : List (Stamp d N),
      (l.map Stamp.price).sum ≤ ((N-1)^2)/4 ∧
      (N ≤ 6 → (l.map Stamp.price).sum ≤ N-2) ∧
      (∀ t : G, (l.map (Stamp.point t)).sum = ∑ i, if t = x i then sgn i else 0) ∧
      (∀ c ∈ l, ∀ t, Stamp.point t c ≠ 0 → d • t = 0) ∧
      (∀ c ∈ l, d • (c.p • c.a) = 0 ∧ ∀ u ∈ K c.p, d • (c.a + u) = 0) := by
  obtain ⟨l,h,g⟩ := compress n x sgn pn dx unit jump
  refine ⟨l,h.trans (budget_le N),?_,?_,?_,?_⟩
  · intro small
    simpa [budget,small] using h
  · intro t
    rw [eval_list,g]
    simp only [Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    by_cases eq : t = x i <;> simp [unitAt,eq]
  · intro c _ t ne
    apply support c t
    have ee : Stamp.point t c = c.tag t := by simpa using eval_list [c] t
    rwa [← ee]
  · intro c _
    exact ⟨by rw [smul_comm, c.base, smul_zero], fun _ hu => c.allowed hu⟩

end Jump
