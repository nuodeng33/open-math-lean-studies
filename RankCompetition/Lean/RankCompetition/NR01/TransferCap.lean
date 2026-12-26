module

public import RankCompetition.NR01.TransferMean

/-! A smooth envelope for a finite profile. For an admissible pair of
profiles the two envelopes have product at most the square of the height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

structure Smoothing (n : ℕ) where
  c : ℝ
  p : ℕ
  pos : 0 < c
  ne : p ≠ 0
  enough : (n:ℝ) ≤ c^p

variable {n : ℕ} {z : Pt} {a b : Profile n}

lemma Smoothing.exists_of_one_lt {c : ℝ} (hc : 1 < c) (n : ℕ) :
    ∃ s : Smoothing n, s.c = c := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ((n : ℝ)+1) hc
  have h : p ≠ 0 := by
    intro he
    rw [he, pow_zero] at hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨⟨c,p,by linarith,h,by linarith⟩,rfl⟩

namespace Profile

def admissible (a b : Profile n) := ∀ i ∈ a.idx, ∀ j ∈ b.idx,
  a.ht i * b.ht j ≤ (max 0 (|a.center i-b.center j|-1))^2

lemma admissible.swap (h : a.admissible b) : b.admissible a := by
  intro i hi j hj
  rw [abs_sub_comm,mul_comm]
  exact h j hj i hi

def tent (a : Profile n) (i : Fin n) := branch (a.center i) (a.ht i)
def cap (a : Profile n) (s : Smoothing n) := powerMean a.idx a.tent s.p s.c

lemma tent_gauge (a : Profile n) (ht : 0 < z.2) :
    ∀ i ∈ a.idx, Gauge (a.tent i) z :=
  fun i hi => branch_gauge _ (a.positive i hi) ht

lemma cap_gauge (a : Profile n) (s : Smoothing n) (ht : 0 < z.2) :
    Gauge (a.cap s) z :=
  powerMean_gauge a.nonempty (a.tent_gauge ht) s.ne s.pos

lemma cap_lower (a : Profile n) (s : Smoothing n) (ht : 0 < z.2) {i}
    (hi : i ∈ a.idx) : a.tent i z ≤ s.c * a.cap s z :=
  powerMean_lower a.nonempty (a.tent_gauge ht) s.ne s.pos hi

lemma cap_upper (a : Profile n) (s : Smoothing n) (ht : 0 < z.2) {d : ℝ}
    (h : ∀ i ∈ a.idx, a.tent i z ≤ d) : a.cap s z ≤ d := by
  have hc : a.idx.card ≤ n := by simpa using card_le_univ a.idx
  exact powerMean_upper a.nonempty (a.tent_gauge ht) s.ne s.pos
    ((show (a.idx.card:ℝ) ≤ n by exact_mod_cast hc).trans s.enough) h

lemma cap_mul (s : Smoothing n) (ht : 0 < z.2) (h : a.admissible b) :
    a.cap s z * b.cap s z ≤ z.2^2 := by
  apply (le_div_iff₀ (b.cap_gauge s ht).pos).mp
  apply a.cap_upper s ht
  intro i hi
  rw [le_div_iff₀ (b.cap_gauge s ht).pos, mul_comm]
  apply (le_div_iff₀ (a.tent_gauge ht i hi).pos).mp
  apply b.cap_upper s ht
  intro j hj
  rw [le_div_iff₀ (a.tent_gauge ht i hi).pos, mul_comm]
  exact branch_product ht (h i hi j hj)

end Profile

end RankCompetition.NR01.Transfer
