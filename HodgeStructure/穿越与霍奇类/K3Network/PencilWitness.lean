import PencilLaurent
import PencilGrid
import PencilTangent

namespace KSPencil

def beta (j : ℤ) : ℚ := ((10*j-33:ℤ):ℚ)/42
def gamma (j : ℤ) : ℚ := ((15-2*j:ℤ):ℚ)/42

theorem oddSafe (n : ℤ) (ho : n%2=1) : Away ((n:ℚ)/42) := by
  intro i hi
  have h : ((n+42*i:ℤ):ℚ) = 0 := by
    push_cast
    have : (n:ℚ) / 42 = -(i:ℚ) := eq_neg_of_add_eq_zero_left hi
    rw [div_eq_iff (by norm_num : (42:ℚ)≠0)] at this
    rw [this]
    ring
  have hz : n+42*i=0 := by exact_mod_cast h
  omega

theorem valid (j : ℤ) : Keys (beta j) (gamma j) (-7/2) := by
  refine ⟨oddSafe _ (by omega),oddSafe _ (by omega),?_,?_⟩
  · rw [show (-7/2:ℚ)=((-147:ℤ):ℚ)/42 by norm_num]
    exact oddSafe _ (by decide)
  · have he : beta j + gamma j + -7/2 = ((8*j-165:ℤ):ℚ)/42 := by
      unfold beta gamma
      push_cast
      ring
    rw [he]
    exact oddSafe _ (by omega)

theorem matchPowers (j : ℤ) :
    4*beta j-gamma j=(j:ℚ)+1-9/2 ∧ beta j+5*gamma j=1 := by
  unfold beta gamma
  push_cast
  constructor <;> ring

theorem character (i j : Fin 21)
    (h : ((i.val:ℤ)-102)%21=((j.val:ℤ)-102)%21) : i=j := by
  apply Fin.ext
  omega

theorem probe (j : ℤ) :
    let b := beta j
    let c := gamma j
    let a : ℚ := -7/2
    (4*b-c=(j:ℚ)+1-9/2 ∧ b+5*c=1) ∧
    (∀ i l m, test b c a (i+1) l m + test b c a i (l+1) m + test b c a i l (m+1) =
       test b c a i l m) ∧
    (∀ i l m : ℤ, (b+(i:ℚ))*test b c a i l (m+1)=(a+(m:ℚ))*test b c a (i+1) l m) ∧
    (∀ i l m : ℤ, (c+(l:ℚ))*test b c a i l (m+1)=(a+(m:ℚ))*test b c a i (l+1) m) ∧
    test b c a 0 0 0=1 ∧
    (∀ i, rise (b+c+a) i ≠ 0) := by
  exact ⟨matchPowers j, relation (valid j), left (valid j), right (valid j),
    normalized _ _ _, riseUnit (valid j).total⟩

end KSPencil