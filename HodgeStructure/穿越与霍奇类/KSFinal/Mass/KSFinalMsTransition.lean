import KSFinalMsPhase

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


theorem strict_iff (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) (ho : n%2=1)
    (m l : ℕ) (hm : m%2=1) (hl : l≤Fintype.card I) (hn : n=Fintype.card I*m+2*l) :
    floorTerm (Fintype.card I) m l * size x < cost u k x ↔ x≠0 ∧ ¬balanced m x := by
  have hh := optimal_iff u hu k x h ho m l hm hl hn
  have he := tensor_cost u hu k x h (support u (units u hu) _ h ho) m l hm hl hn
  constructor
  · intro hs
    have hn' : ¬balanced m x := fun hb => hs.ne' (hh.mpr hb)
    exact ⟨fun hx => hn' (by rw [hx];intro t ht; exact False.elim (ht rfl)),hn'⟩
  rintro ⟨_,hb⟩
  exact lt_of_le_of_ne he (fun he' => hb (hh.mp he'.symm))

/-- For every minimizing input the existence of a strictly worse
    nonzero successor is determined solely by the order and dimension. -/
theorem law (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I (n+2)) (hx : x≠0) (h : fixed u x)
    (m l : ℕ) (hn : n+2=Fintype.card I*m+2*l) (hd : Fintype.card I<n+2)
    (ho : (n+2)%2=1) (hm : m%2=1) (hl : l<Fintype.card I)
    (he : cost u k x=floorTerm (Fintype.card I) m l*size x) :
    (∃ π : Equiv.Perm (Fin (n+2)),
      floorTerm (Fintype.card I) (nextLevel m l) (nextCount (Fintype.card I) l) *
        size (first u (relabel π x)) < cost u k (first u (relabel π x))) ↔
      1<m ∧ 0<l := by
  have hb := (optimal_iff u hu k x h ho m l hm hl.le hn).mp he
  obtain ⟨ha,hc,hv⟩ := next_parameters _ _ _ hm hl hn hd
  rw [← balanced_law u hu k x hx m l hn hd hb hm hl]
  apply exists_congr
  intro π
  exact strict_iff u hu k _ (first_fixed u (units u hu) _ (relabel_fixed π u _ h))
    (by omega) _ _ ha hc.le hv

theorem rank21 (u : Fin 21→ℚ) (hu : ∀ i, u i*u i=1) (k : Fin 21) :
    (∀ x : Tensors (Fin 21) 65, fixed u x → 180*size x ≤ cost u k x) ∧
    (∃ x : Tensors (Fin 21) 65, x≠0 ∧ fixed u x ∧ cost u k x=180*size x) ∧
    ∀ x : Tensors (Fin 21) 65, x≠0 → fixed u x → cost u k x=180*size x →
      leakage u k 3 x=120*size x ∧
      ∃ π : Equiv.Perm (Fin 65),
        126*size (first (n:=63) u (relabel π x)) < cost u k (first (n:=63) u (relabel π x)) := by
  obtain ⟨h1,h2,h3⟩ := first_strict u hu k
  refine ⟨h1,h2,?_⟩
  intro x hx h he
  refine ⟨(h3 x hx h he).1,?_⟩
  have hg : floorTerm (Fintype.card (Fin 21)) 3 1=180 := by norm_num [floorTerm]
  rw [← hg] at he
  have hv := (law (n:=63) u hu k x hx h 3 1 (by simp) (by simp) (by decide)
    (by decide) (by simp) he).mpr ⟨by decide,by decide⟩
  have h4 : floorTerm (Fintype.card (Fin 21)) (nextLevel 3 1)
      (nextCount (Fintype.card (Fin 21)) 1)=126 := by norm_num [floorTerm,nextLevel,nextCount]
  rwa [h4] at hv

end Mass
end
end KSFinal
