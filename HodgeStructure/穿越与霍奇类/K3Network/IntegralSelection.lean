import IntegralTable

namespace IntegralLoops

abbrev Reader := Fin 30 → ℤ

def prescribe (v : Fin 22 → Reader) : Table :=
  fun j i => if h : i.val < 22 then v ⟨i.val,h⟩ j else 0

def proj (t : Table) (i : Fin 28) : Reader := fun j => t j i

def head (i : Fin 22) : Fin 28 := ⟨i.val, by omega⟩

def tail (i : Fin 6) : Fin 28 := ⟨i.val+22, by omega⟩

theorem first (v : Fin 22 → Reader) (i : Fin 22) :
    proj (prescribe v) (head i) = v i := by
  funext j
  simp [prescribe, proj, head]

theorem last (v : Fin 22 → Reader) (i : Fin 6) :
    proj (prescribe v) (tail i) = 0 := by
  funext j
  simp [prescribe, proj, tail]

def evenCol (i : Fin 14) : Fin 28 := ⟨2*i.val,by omega⟩
def oddCol (i : Fin 14) : Fin 28 := ⟨2*i.val+1,by omega⟩

def activePair (v : Fin 22 → Reader) (i : Fin 14) : Reader × Reader :=
  if h : i.val < 11 then
    (v ⟨2*i.val,by omega⟩, v ⟨2*i.val+1,by omega⟩)
  else (0,0)

theorem selected (v : Fin 22 → Reader) (i : Fin 14) :
    (proj (prescribe v) (evenCol i), proj (prescribe v) (oddCol i)) =
      activePair v i := by
  by_cases h : i.val < 11
  · have he : evenCol i = head ⟨2*i.val,by omega⟩ := rfl
    have ho : oddCol i = head ⟨2*i.val+1,by omega⟩ := rfl
    rw [activePair, dite_eq_left h, he, ho, first, first]
  · have he : evenCol i = tail ⟨2*i.val-22,by omega⟩ := by
      apply Fin.ext
      simp [evenCol,tail]
      omega
    have ho : oddCol i = tail ⟨2*i.val+1-22,by omega⟩ := by
      apply Fin.ext
      simp [oddCol,tail]
      omega
    rw [activePair, dite_eq_right h, he, ho, last, last]

def active : Finset (Fin 14) :=
  Finset.univ.filter fun i => i.val < 11

theorem activeSize : active.card = 11 := by decide +kernel

theorem clean (s : Finset (Fin 14)) (h : s.card = 11) (hs : s ≠ active) :
    ∃ i ∈ s, 11 ≤ i.val := by
  by_contra! h0
  have hin : s ⊆ active := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 i hi⟩
  exact hs (Finset.eq_of_subset_of_card_le hin (by rw [activeSize,h]))

variable {Γ : Type} [Group Γ] {G : ℕ → Type} [∀ n, Group (G n)]
variable (S : System Γ G)

theorem oneLoop (v : Fin 22 → Reader) :
    ∃ g, g ∈ S.ker ∧
      (∀ i : Fin 14, (proj (S.b g) (evenCol i), proj (S.b g) (oddCol i)) = activePair v i) ∧
      ∀ s : Finset (Fin 14), s.card = 11 → s ≠ active →
        ∃ i ∈ s, proj (S.b g) (evenCol i) = 0 ∧ proj (S.b g) (oddCol i) = 0 := by
  obtain ⟨g,hg,he⟩ := simultaneous S (prescribe v)
  refine ⟨g,hg,?_,?_⟩
  · rw [he]
    exact selected v
  · intro s h hs
    obtain ⟨i,hi,hoge⟩ := clean s h hs
    have he0 := selected v i
    rw [activePair, dite_eq_right (not_lt.mpr hoge)] at he0
    rw [he]
    exact ⟨i,hi,Prod.mk.inj he0⟩

end IntegralLoops
