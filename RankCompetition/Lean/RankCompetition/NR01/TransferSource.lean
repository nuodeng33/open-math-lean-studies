module

public import RankCompetition.NR01.TransferTrace
public import RankCompetition.NR01.TransferCap

/-! At points away from all endpoints a profile either has one active
source interval or is separated from every interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer

lemma separated_cells {x c d : ℝ} (hx : x ∈ Set.Ioo (left c) (right c))
    (h : 1 ≤ |c-d|) : x < left d ∨ right d < x := by
  obtain ⟨hl,hr⟩ := hx
  unfold left right at *
  rcases le_total 0 (c-d) with e | e
  · rw [abs_of_nonneg e] at h
    exact Or.inr (by linarith)
  rw [abs_of_nonpos e] at h
  exact Or.inl (by linarith)

namespace Profile

variable {x : ℝ} {n : ℕ} {a b : Profile n} {i : Fin n}

def Live (a : Profile n) (x : ℝ) (i : Fin n) :=
  i ∈ a.idx ∧ x ∈ Set.Ioo (left (a.center i)) (right (a.center i))

def Quiet (a : Profile n) (x : ℝ) :=
  ∀ i ∈ a.idx, x < left (a.center i) ∨ right (a.center i) < x

def RegularAt (a : Profile n) (x : ℝ) := a.Quiet x ∨ ∃ i, a.Live x i

lemma Live.others (h : a.Live x i) {j} (hj : j ∈ a.idx) (he : j ≠ i) :
    x < left (a.center j) ∨ right (a.center j) < x :=
  separated_cells h.2 (a.separate i h.1 j hj he.symm)

lemma Live.opposite (hx : a.Live x i) (h : a.admissible b) : b.Quiet x := by
  intro j hj
  apply separated_cells hx.2
  by_contra! he
  have hp := h i hx.1 j hj
  rw [max_eq_left (sub_nonpos.mpr he.le), zero_pow (by decide : 2 ≠ 0)] at hp
  exact (mul_pos (a.positive i hx.1) (b.positive j hj)).not_ge hp

lemma mix_centered {k A : Fin n → ℝ}
    (h : ∀ i ∈ a.idx, (beam (a.center i)).Centered x (k i) (A i)) :
    a.wave.Centered x (∑ i ∈ a.idx, a.ht i * k i) (∑ i ∈ a.idx, a.ht i * A i) := by
  have h₀ (f : Wave → Field)
      (hf : ∀ i ∈ a.idx, Trace (fun t => f (beam (a.center i)) (x,t) / t^2) 0) :
      Trace (fun t => a.mix f (x,t)/t^2) 0 := by
    have hsum := tendsto_finsetSum a.idx (fun i hi => (hf i hi).const_mul (a.ht i))
    simpa only [mul_zero,sum_const_zero,mix,Finset.sum_div,mul_div_assoc] using! hsum
  refine ⟨?_,h₀ Wave.U (fun i hi => (h i hi).u),?_,h₀ Wave.X (fun i hi => (h i hi).a),
    h₀ Wave.Y (fun i hi => (h i hi).b)⟩
  · apply (tendsto_finsetSum a.idx (fun i hi => (h i hi).f.const_mul (a.ht i))).congr
    intro t
    simp only [wave,mix,← sum_sub_distrib,sum_div,mul_sub,mul_div_assoc,sub_div]
  · apply (tendsto_finsetSum a.idx (fun i hi => (h i hi).v.const_mul (a.ht i))).congr
    intro t
    simp only [wave,mix,← sum_add_distrib,sum_div,mul_add,mul_div_assoc,add_div]

lemma centered_of_exists {k : Fin n → ℝ}
    (h : ∀ i ∈ a.idx, ∃ A, (beam (a.center i)).Centered x (k i) A) :
    ∃ A, a.wave.Centered x (∑ i ∈ a.idx, a.ht i * k i) A := by
  choose! g hg using h
  exact ⟨_,mix_centered (A := g) hg⟩

lemma Live.centered (hx : a.Live x i) :
    ∃ A, a.wave.Centered x (a.ht i) A := by
  let k := fun j : Fin n => if j = i then (1:ℝ) else 0
  have h (j) (hj : j ∈ a.idx) : ∃ A, (beam (a.center j)).Centered x (k j) A := by
    by_cases e : j = i
    · subst j
      simpa [k] using beam_inside (a.center i) hx.2
    simpa [k,e] using beam_outside (a.center j) (hx.others hj e)
  simpa [k,hx.1] using centered_of_exists h

lemma Quiet.centered (hx : a.Quiet x) :
    ∃ A, a.wave.Centered x 0 A := by
  simpa using centered_of_exists (a := a) (x := x) (k := fun _ => 0)
    (fun i hi => beam_outside _ (hx i hi))

end Profile

end RankCompetition.NR01.Transfer
