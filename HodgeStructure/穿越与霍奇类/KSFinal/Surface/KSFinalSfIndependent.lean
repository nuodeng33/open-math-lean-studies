import KSFinalSfExtremes

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def Independent (f : Value a) (A : Finset (Key a)) :=
  ∀ i∈A, ∀ j∈A, Up i j → ∀ b, favors b (f i) → ¬ favors b (f j)

def weight (f : Value a) (A : Finset (Key a)) := ∑ i∈A, |f i|

def active (t : Value a) := Finset.univ.filter fun k => t k≠0

def mask (f : Value a) (A : Finset (Key a)) : Value a :=
  fun i => if i∈A then amplitude (f i) else 0

variable {f t : Value a} {A : Finset (Key a)}

theorem mask_weight (f : Value a) (A : Finset (Key a)) :
    score (mask f A) f=weight f A := by
  rw [score,weight]
  simp [mask,ite_mul,amplitude_abs]

theorem independent_test (h : Independent f A) : Test (mask f A) := by
  constructor
  · intro i
    unfold mask
    split
    · exact range_amplitude _
    simp
  intro i j hij
  have hi := range_amplitude (f i)
  have hj := range_amplitude (f j)
  unfold mask
  split_ifs with hi' hj'
  · have hn := h i hi' j hj' hij true
    have hp := h i hi' j hj' hij false
    simp only [favors,Bool.false_eq_true,ite_true,ite_false] at hn hp
    unfold amplitude
    rw [abs_eq_max_neg]
    split_ifs <;> omega
  · rwa [add_zero]
  · rwa [zero_add]
  simp

theorem mask_active (ht : Test t) (ha : Aligned f t) : mask f (active t)=t := by
  funext i
  have hp := ht.1 i
  have h0 := ha i false
  have h1 := ha i true
  rw [abs_eq_max_neg] at hp
  simp [multiplier,favors] at h0 h1
  simp only [mask,active,Finset.mem_filter,Finset.mem_univ,true_and,amplitude]
  split_ifs <;> omega

theorem active_independent (ht : Test t) (ha : Aligned f t) : Independent f (active t) := by
  intro i hi j hj hij b h1 h2
  have h := ht.2 i j hij
  rw [← mask_active ht ha] at h
  simp only [mask,ite_eq_left hi,ite_eq_left hj,abs_eq_max_neg,amplitude] at h
  cases b <;> simp only [favors,Bool.false_eq_true,ite_true,ite_false] at h1 h2 <;>
    split_ifs at h <;> omega

theorem independent_formula {S : Word} (hl : ∀ x∈S, live a x) (h : Makes a S) :
    ∃ n : ℕ, IsLeast {m | Build a S m} n ∧
      IsGreatest {z | ∃ A, Independent (signal a S) A ∧ weight (signal a S) A=z} (n:ℤ) := by
  obtain ⟨n,t,hn,hw,ha,hh⟩ := simultaneous hl h
  refine ⟨n,⟨hn,?_⟩,⟨⟨active t,active_independent hw ha,?_⟩,?_⟩⟩
  · intro m hm
    have hb := (le_abs_self _).trans (Build.lower hm hw)
    omega
  · rw [← mask_weight,mask_active hw ha,hh]
  rintro _ ⟨A,hA,rfl⟩
  rw [← mask_weight]
  exact (le_abs_self _).trans (hn.lower (independent_test hA))

end Surface
end
end KSFinal
