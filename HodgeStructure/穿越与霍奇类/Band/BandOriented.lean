import BandCost

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def turn (a : ℝ) (x : κ → ℝ) : κ → ℝ := fun k => a * x k

theorem dotTurn (a b : ℝ) (x y : κ → ℝ) :
    dot (turn a x) (turn b y) = (a*b) * dot x y := by
  unfold dot turn
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

structure Simplex (u : ι → κ → ℝ) (E : ℝ) : Prop where
  diag : ∀ i, square (u i) = 1-E
  off : ∀ i j, i ≠ j → dot (u i) (u j) = -E

omit [Fintype ι] in
theorem orient {u : ι → κ → ℝ} {E : ℝ}
    (hd : ∀ i, square (u i) = 1-E)
    {s : ι → ℝ} (hs : ∀ i, s i^2 = 1)
    (hc : ∀ i j, i ≠ j → dot (u i) (u j) = -E * s i * s j) :
    Simplex (fun i => turn (s i) (u i)) E := by
  constructor
  · intro i
    change dot _ _ = _
    rw [dotTurn, ←pow_two, hs i, one_mul]
    exact hd _
  · intro i j h
    rw [dotTurn, hc _ _ h]
    calc
      _ = -E * s i^2 * s j^2 := by ring
      _ = _ := by rw [hs,hs,mul_one,mul_one]

theorem orientCritical {α : Type} [Fintype α]
    {p : α → ι → ℝ} {v : α → ι → κ → ℝ} {E : ℝ}
    (he : 0 < E) (hn : (Fintype.card α : ℝ) * E = 1)
    (hp : ∀ a, ∑ i, p a i = 1) (hs : Sufficient p)
    (ha : ClosedFit p v E) (hd : ¬ Indep (centers p v)) :
    (∀ a i, 0 < p a i → v a i = centers p v a) ∧
    ∃ s : α → ℝ, (∀ i, s i ^ 2 = 1) ∧
      Simplex (fun i => turn (s i) (centers p v i)) E := by
  obtain ⟨eq,hdiag,s,hsq,hg⟩ := critical he hn hp hs ha hd
  exact ⟨eq,s,hsq,orient hdiag hsq hg⟩

theorem simplexZero {u : ι → κ → ℝ} {E : ℝ}
    (hc : Simplex u E) (hn : (Fintype.card ι : ℝ) * E = 1) :
    avg (fun _ => 1) u = 0 := by
  classical
  have h (i j : ι) : dot (u i) (u j) = unitAt i j - E := by
    by_cases e : i = j
    · subst j
      simpa [square,unitAt] using hc.diag i
    · simp [hc.off _ _ e, unitAt, Ne.symm e]
  have hh (i : ι) : dot (u i) (avg (fun _ => 1) u) = 0 := by
    rw [right_distribute]
    simp_rw [one_mul,h,sum_sub_distrib]
    simp [unitAt, hn]
  apply square_zero
  rw [sub_zero]
  unfold square
  rw [distribute]
  simp [hh]

theorem zeroColumn {u : ι → κ → ℝ} {E : ℝ}
    (hc : Simplex u E) (hn : (Fintype.card ι : ℝ) * E = 1)
    (x : κ → ℝ) : ∑ i, dot (u i) x = 0 := by
  have h := distribute (fun _ => 1) u x
  rw [simplexZero hc hn] at h
  simpa [dot] using h.symm

end Band
