import KSFinalOddSlots

namespace KSFinal
noncomputable section
namespace OddLie



open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}

theorem zero_entry (t : Fin a→I) (i k : I)
    (hi : (sites t i).card%2=1) (hk : ∀ p, t p≠k)
    (u v : ℚ) (hu : u≠0) (T : ArrayT I ℚ a)
    (ht : action (Matrix.single i k v-Matrix.single k i u) T=0) : T t=0 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(sites t i).card by omega)
  have hip : t p=i := (Finset.mem_filter.mp hp).2
  have h : i≠k := fun he => hk p (hip.trans he)
  have he : shifted t k ∅=t := by ext; simp [shifted]
  refine Eq.trans (congrArg T he.symm)
    (no_odd (sites t i) hi u v hu (fun R => T (shifted t k R)) ?_)
  intro R hr
  have hh := congrFun ht (shifted t k R)
  simp only [action,Finset.sum_apply,Pi.zero_apply] at hh
  refine Eq.trans ?_ hh
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (sites t i)) ?_)
  · apply Finset.sum_congr rfl
    intro r hri
    have ht' : t r=i := (Finset.mem_filter.mp hri).2
    rw [slot_turn _ _ _ h]
    by_cases h' : r∈R
    · have hm : shifted t k R r=k := ite_eq_left h'
      rw [ite_eq_left h',jump,ite_eq_left h',hm,ite_eq_right h.symm,ite_eq_left rfl,
        ← ht',clear_shift]
    have hm : shifted t k R r=i := (ite_eq_right h').trans ht'
    rw [ite_eq_right h',jump,ite_eq_right h',hm,ite_eq_left rfl,set_shift]
  intro r _ hri
  have h' : r∉R := fun hm => hri (Finset.mem_powerset.mp hr hm)
  have hm : shifted t k R r=t r := ite_eq_right h'
  have hn : t r≠i := fun he => hri (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  rw [slot_turn _ _ _ h,hm,ite_eq_right hn,ite_eq_right (hk r)]

variable {J : Type} [Fintype J] [DecidableEq J] (F : Family ℚ I (Matrix J J ℚ)) {b : ℕ}

/-- The odd external slots themselves certify nontriviality of the first
    derivative whenever there are fewer of them than orthogonal axes. -/
theorem odd_detect (q : Mixed I J a b) (ha : a%2=1) (hlt : a<Fintype.card I)
    (hq : q≠0) : detected F q := by
  by_contra hn
  apply hq
  funext t j
  obtain ⟨i,hi⟩ := sites_odd t ha
  obtain ⟨k,hk⟩ := missing t hlt
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(sites t i).card by omega)
  have hik : i≠k := fun he => hk p (((Finset.mem_filter.mp hp).2).trans he)
  have hh : E q (turn F i k)=0 := Classical.byContradiction fun h => hn ⟨i,k,hik,h⟩
  rw [turn,map_smul,smul_eq_zero] at hh
  have he := hh.resolve_left (by norm_num)
  exact zero_entry t i k hi hk (F.ν i) (F.ν k) (F.nz i)
    (fun r => q r j) (funext fun r => congrFun (congrFun he r) j)

theorem odd_recover (q : Mixed I J a b) (hn : Fintype.card I%2=1)
    (ha : a%2=1) (hlt : a<Fintype.card I)
    (hg : diagonal F q) (hq : q≠0)
    (i k : I) (hi : i≠k) (X : Matrix J J ℚ) :
    X∈skew F ∧ D q X = E q (turn F i k) ↔ X=F.E i*F.E k :=
  recover F q hn hg (odd_detect F q ha hlt hq) i k hi X

end OddLie
end
end KSFinal
