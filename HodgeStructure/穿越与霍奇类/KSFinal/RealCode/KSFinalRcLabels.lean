import KSFinalRmRigidity

namespace KSFinal
namespace RealCode

open RealPairs

abbrev Choice (ι : Type*) := ι → Bool

def pick (s : Bool) (a b : ℕ) : ℕ := if s then b else a
def best (a b : ℕ) : Bool := decide (a < b)
def width (a b : ℕ) : ℕ := max a b - min a b

def loss (s t : Bool) (w : ℕ) : ℕ := if s = t then 0 else w

theorem pick_best (a b : ℕ) : pick (best a b) a b = max a b := by
  simp [pick,best]
  split <;> omega

theorem pick_loss (s : Bool) (a b : ℕ) :
    pick s a b + loss s (best a b) (width a b) = max a b := by
  cases s <;> simp [pick,loss,best,width] <;> split_ifs <;> omega

theorem loss_zero {s t : Bool} {w : ℕ} (h : 0 < w) : loss s t w = 0 ↔ s = t := by
  simp [loss, h.ne']

variable {ι : Type*} [Fintype ι]

def gain (u v : Counts ι) (s : Choice ι) : ℕ := ∑ i, pick (s i) (u i) (v i)
def score (u v : Counts ι) : ℕ := ∑ i, max (u i) (v i)
def winner (u v : Counts ι) : Choice ι := fun i => best (u i) (v i)
def weight (u v : Counts ι) : Counts ι := fun i => width (u i) (v i)
def distance (w : Counts ι) (s t : Choice ι) : ℕ := ∑ i, loss (s i) (t i) (w i)

theorem gain_winner (a b : Counts ι) : gain a b (winner a b) = score a b := by
  unfold gain winner score
  exact Finset.sum_congr rfl fun _ _ => pick_best _ _

theorem missing_weight (a b : Counts ι) (s : Choice ι) :
    gain a b s + distance (weight a b) s (winner a b) = score a b := by
  unfold gain distance score
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => pick_loss _ _ _

theorem optimal_code (a b : Counts ι) (C : Finset (Choice ι)) (h : C.Nonempty) :
    ∃ s ∈ C, (∀ t ∈ C, gain a b t ≤ gain a b s) ∧
       (∀ t ∈ C, distance (weight a b) s (winner a b) ≤
                  distance (weight a b) t (winner a b)) ∧
       score a b - gain a b s = distance (weight a b) s (winner a b) := by
  obtain ⟨s, hs, e⟩ := Finset.exists_max_image C (gain a b) h
  have := missing_weight a b s
  refine ⟨s,hs,e,?_,by omega⟩
  intro t ht
  have := e t ht
  have := missing_weight a b t
  omega

end RealCode
end KSFinal
