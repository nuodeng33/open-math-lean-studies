import KSFinalSfWitness

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem solve (f : Value a) : Witness f := by
  suffices h : ∀ n, ∀ g : Value a, mass g=n → Witness g from h (mass f) _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hg
    by_cases he : g=0
    · rw [he]
      exact origin a
    obtain ⟨k,b,hz,hk⟩ := deepest he
    have hm := reduce_mass hk
    by_cases hp : ∃ i, Up i k ∧ favors b (g i)
    · obtain ⟨i,hi,hi'⟩ := hp
      have hu : favors b (reduce g k b i) := by rwa [reduce_other _ hi.ne.symm]
      have hn := reduce_mass hu
      exact split_two hz hk hi hi' (ih (mass (reduce (reduce g k b) i b)) (by omega) _ rfl)
    exact split_one hz hk hp (ih (mass (reduce g k b)) (by omega) _ rfl)

variable {S : Word}

theorem simultaneous (hl : ∀ x∈S, live a x) (h : Makes a S) :
    ∃ n t, Build a S n ∧ Test t ∧ Aligned (signal a S) t ∧
      score t (signal a S)=(n:ℤ) := by
  obtain ⟨T,n,t,hT,he,ht,ha,hh⟩ := solve (signal a S)
  have hS := same_signal hl h hT he
  have he' := hS.lower ht
  exact ⟨n,t,hS,ht,ha,le_antisymm ((le_abs_self _).trans he') hh⟩

theorem minmax (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) (h : allSigns a S) :
    ∃ n : ℕ, IsLeast {m | Build a S m} n ∧
      IsGreatest {v | ∃ t, Test t ∧ score t (signal a S)=v} (n:ℤ) := by
  obtain ⟨n,t,hn,hw,_,hh⟩ := simultaneous hl ((criterion hl he ht).mp h)
  refine ⟨n,⟨hn,?_⟩,⟨⟨t,hw,hh⟩,?_⟩⟩
  · intro m hm
    have hh' := (le_abs_self _).trans (Build.lower hm hw)
    omega
  rintro _ ⟨v,hv,rfl⟩
  exact (le_abs_self _).trans (hn.lower hv)

theorem decision (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) (m : ℕ) :
    (∃ n≤m, Build a S n) ↔
      allSigns a S ∧ ∀ t, Test t → score t (signal a S)≤(m:ℤ) := by
  constructor
  · rintro ⟨n,hn,h⟩
    refine ⟨made_signs h.makes,fun t hw => ?_⟩
    have hh := (le_abs_self _).trans (h.lower hw)
    omega
  rintro ⟨h,hf⟩
  obtain ⟨n,t,hn,hw,_,hh⟩ := simultaneous hl ((criterion hl he ht).mp h)
  have hm := hf t hw
  exact ⟨n,by omega,hn⟩

end Surface
end
end KSFinal
