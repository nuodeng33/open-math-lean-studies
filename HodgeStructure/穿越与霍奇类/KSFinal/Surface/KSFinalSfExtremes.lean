import KSFinalSfDual

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def amplitude (z : ℤ) : ℤ := if z<0 then -1 else if 0<z then 1 else 0

theorem range_amplitude (z : ℤ) : |amplitude z|≤1 := by
  unfold amplitude
  split_ifs <;> norm_num

theorem amplitude_abs (z : ℤ) : amplitude z * z=|z| := by
  unfold amplitude
  split_ifs <;> simp only [neg_mul,one_mul,zero_mul,abs_eq_max_neg] <;> omega

def halfTest (f : Value a) (b : ℕ) : Value a :=
  fun i => if i.1.val%2=b then amplitude (f i) else 0

theorem half_test (f : Value a) (b : ℕ) : Test (halfTest f b) := by
  constructor
  · intro i
    unfold halfTest
    split
    · exact range_amplitude _
    simp
  intro i j h
  have hp := h.1
  unfold halfTest
  split_ifs <;> first | omega | simp [range_amplitude]

theorem score_halves (S : Word) (a : ℕ) :
    score (halfTest (signal a S) 0) (signal a S)+
    score (halfTest (signal a S) 1) (signal a S)=cost a S := by
  rw [score,score,← Finset.sum_add_distrib,cost_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.1.val%2=0
  · simp only [halfTest,h,ite_true,Nat.zero_ne_one,ite_false,zero_mul,add_zero,amplitude_abs]
    rfl
  have hh : i.1.val%2=1 := by omega
  simp only [halfTest,hh,ite_true,Nat.one_ne_zero,ite_false,zero_mul,zero_add,amplitude_abs]
  rfl

theorem test_ceiling (S : Word) {t : Value a} (h : Test t) :
    score t (signal a S)≤cost a S := by
  rw [score_signal,cost_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.1 i)

theorem half_bound {S : Word} {n : ℕ} (h : Build a S n) : cost a S≤2*(n:ℤ) := by
  have ht := (le_abs_self _).trans (h.lower (half_test (signal a S) 0))
  have hu := (le_abs_self _).trans (h.lower (half_test (signal a S) 1))
  rw [← score_halves]
  omega

theorem between {S : Word} (hl : ∀ x∈S, live a x) (h : Makes a S) :
    ∃ n : ℕ, IsLeast {m | Build a S m} n ∧ (n:ℤ)≤cost a S ∧ cost a S≤2*(n:ℤ) := by
  obtain ⟨n,t,hn,hw,_,hh⟩ := simultaneous hl h
  refine ⟨n,⟨hn,?_⟩,hh.ge.trans (test_ceiling S hw),half_bound hn⟩
  intro m hm
  have hb := (le_abs_self _).trans (Build.lower hm hw)
  omega

end Surface
end
end KSFinal
