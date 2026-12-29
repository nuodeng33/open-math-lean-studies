import SlotSigns

noncomputable section
open Finset
namespace SlotCharge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (a b : ℝ) (x : Word ι) : ℝ := a + b * ch univ x

def read (p : Finset (Finset ι)) (x : Word ι) : ℝ :=
  ∑ s ∈ p, ch s x

theorem outside {s t : Finset ι} (h : s.card + t.card < Fintype.card ι) :
    ∑ x : Word ι, ch univ x * (ch s x * ch t x) = 0 := by
  have hl := (card_union_le s t).trans_lt h
  rw [← card_univ] at hl
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hl
  simp only [mem_union,not_or] at hi
  apply gone _ i
  intro x
  simp [shift,hi.1,hi.2]

theorem weightedZero {s : Finset ι} {b : ℝ} (a : ℝ)
    (hb : b = 0 ∨ 4 < Fintype.card ι) (hs : s.card = 2) :
    ∑ x, mass a b x * ch s x = 0 := by
  have h : s.Nonempty := card_pos.mp (by omega)
  simp only [mass,add_mul,mul_assoc,sum_add_distrib,← mul_sum,mean h,mul_zero,zero_add]
  rcases hb with rfl | hl
  · simp
  · have ne : univ ≠ s := by
      intro e
      rw [← e,card_univ] at hs
      omega
    rw [orth ne,mul_zero]

theorem weightedOrth {s t : Finset ι} {b : ℝ} (a : ℝ)
    (hb : b = 0 ∨ 4 < Fintype.card ι) (hs : s.card = 2) (ht : t.card = 2) :
    ∑ x, mass a b x * (ch s x * ch t x) =
      if s = t then ∑ x : Word ι, mass a b x else 0 := by
  by_cases e : s = t
  · subst t
    simp [chSquare]
  rw [ite_eq_right e]
  have hu : ∑ x, mass a b x * (ch s x * ch t x) =
    a * (∑ x, ch s x * ch t x) + b * (∑ x, ch univ x * (ch s x * ch t x)) := by
    simp [mass,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
  rw [hu,orth e,mul_zero,zero_add]
  rcases hb with rfl | hl
  · simp
  · rw [outside (s := s) (t := t) (by omega),mul_zero]

theorem firstMoment {p : Finset (Finset ι)} {b : ℝ} (a : ℝ)
    (hb : b = 0 ∨ 4 < Fintype.card ι) (hp : ∀ s ∈ p, s.card = 2) :
    ∑ x, mass a b x * read p x = 0 := by
  simp only [read,Finset.mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun s hs => weightedZero a hb (hp s hs))

theorem secondMoment {p : Finset (Finset ι)} {b : ℝ} (a : ℝ)
    (hb : b = 0 ∨ 4 < Fintype.card ι) (hp : ∀ s ∈ p, s.card = 2) :
    ∑ x, mass a b x * (read p x)^2 =
      (p.card : ℝ) * (∑ x : Word ι, mass a b x) := by
  simp only [read,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _s ∈ p, ∑ x : Word ι, mass a b x := by
      apply sum_congr rfl
      intro s hs
      rw [sum_comm]
      calc
        _ = ∑ t ∈ p, if t = s then ∑ x : Word ι, mass a b x else 0 := by
          exact sum_congr rfl (fun t ht => weightedOrth a hb (hp t ht) (hp s hs))
        _ = _ := by simp [hs]
    _ = _ := by simp [Finset.mul_sum]

end SlotCharge
