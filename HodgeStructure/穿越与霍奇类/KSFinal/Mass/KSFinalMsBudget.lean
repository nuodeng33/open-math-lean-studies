import KSFinalMsLower

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem aggregate (x : Tensors I n) :
    ∑ t, (∑ i, ∑ j, pairTerm t i j) * x t ^2 ≤ 2*allMoves x := by
  calc
    _ = ∑ i, ∑ j, ∑ t, pairTerm t i j * x t ^2 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ i, ∑ j, (size (move i j x)+size (move j i x)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_bound i j x
    _ = _ := by
      simp only [Finset.sum_add_distrib,allMoves,two_mul]
      exact congrArg (_+·) Finset.sum_comm

def oddSupport (x : Tensors I n) := ∀ t, x t≠0 → ∀ i, occurrences t i%2=1

theorem lower_moves (x : Tensors I n) (hx : oddSupport x)
    (m l : ℕ) (hm : m%2=1) (hl : l≤Fintype.card I)
    (hn : n=Fintype.card I*m+2*l) :
    2*(floorTerm (Fintype.card I) m l+n)*size x≤2*allMoves x := by
  refine le_trans ?_ (aggregate x)
  rw [size,dot,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← pow_two]
  by_cases hz : x t=0
  · simp [hz]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← total_tangent m l hn t]
  exact Finset.sum_le_sum fun i _ => row_bound m l hl hn t i (by have := hx t hz i;omega)

theorem tensor_cost (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) (hx : oddSupport x)
    (m l : ℕ) (hm : m%2=1) (hl : l≤Fintype.card I)
    (hn : n=Fintype.card I*m+2*l) :
    floorTerm (Fintype.card I) m l * size x ≤ cost u k x := by
  have hh := lower_moves x hx m l hm hl hn
  rw [cost_identity u hu k x h]
  linarith

theorem tail_positive (d m l n : ℕ) (hm : m%2=1) (hl : l≤d)
    (hn : n=d*m+2*l) (hd : d<n) : 0<floorTerm d m l := by
  have ha : (1:ℚ)≤m := by exact_mod_cast (show 1≤m by omega)
  have hb : (l:ℚ)≤d := by exact_mod_cast hl
  have hc := sub_nonneg.mpr ha
  have hx := sub_nonneg.mpr hb
  unfold floorTerm
  by_cases h : l=0
  · rw [h] at hn ⊢
    have hu : 0<d := by
      by_contra hz
      have : d=0 := by omega
      simp [this] at hn
      omega
    have hv : 1<m := by
      by_contra hz
      have : m=1 := by omega
      simp [this] at hn
      omega
    have hy : (0:ℚ)<(m:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hv)
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    positivity
  have hp : 0<l := by omega
  positivity

theorem some_pair (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) (hx : oddSupport x) (hz : x≠0)
    (m l : ℕ) (hm : m%2=1) (hl : l≤Fintype.card I)
    (hn : n=Fintype.card I*m+2*l) (hd : Fintype.card I<n) :
    ∃ p q : Fin n, p≠q ∧ contract u p q x ≠ 0 := by
  have h1 : 0<size x := lt_of_le_of_ne (size_nonneg x) (fun he => hz (size_zero x he.symm))
  have h2 := lt_of_lt_of_le (mul_pos (tail_positive _ _ _ _ hm hl hn hd) h1)
    (tensor_cost u hu k x h hx m l hm hl hn)
  by_contra hh
  have ht : cost u k x=0 := by
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    by_cases he : p=q
    · rw [ite_eq_left he]
    have he' : contract u p q x=0 := Classical.byContradiction fun he' => hh ⟨p,q,he,he'⟩
    simp [he,pairEnergy,he']
  exact h2.ne' ht

end Mass
end
end KSFinal
