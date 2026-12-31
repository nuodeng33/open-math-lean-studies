import OddNeighbors

namespace OddSource

variable {q : ℤ} {S : Set ℤ}

theorem topEntry (hp : Primitive S) (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 2*q+2) :
    ∃ b ∈ S, b ≤ 2*q+2 ∧ ∀ a ∈ S, 1 ≤ a ∧ a ≤ b := by
  classical
  obtain ⟨a,ha,_⟩ := hp 2 (by decide)
  have he : ∃ k : ℕ, ∃ b ∈ S, (2*q+2-b).toNat = k :=
    ⟨_,a,ha,rfl⟩
  obtain ⟨b,hb,hval⟩ := Nat.find_spec he
  refine ⟨b,hb,(hs b hb).2,fun u hu => ⟨(hs u hu).1,?_⟩⟩
  have hle := Nat.find_min' he (show ∃ d ∈ S, (2*q+2-d).toNat = (2*q+2-u).toNat
    from ⟨u,hu,rfl⟩)
  have := hs u hu
  omega

theorem strictlyBelow (hq : 6 ≤ q) (hp : Primitive S)
    (hbound : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 2*q+2)
    (hneq : S ≠ neighbors q) : Strict S q := by
  obtain ⟨b,hb,hmax,hs⟩ := topEntry hp hbound
  by_cases h1 : 1 ∈ S
  · have hu := Word.term h1 1
    rw [one_mul] at hu
    exact strictSmall hq hmax hs hu (by norm_num; omega)
  have two (d : ℤ) (hd : d ∈ S) : 2 ≤ d := by
    have hh := hs d hd
    have hn : d ≠ 1 := fun h => h1 (h ▸ hd)
    omega
  have smaller (a : ℤ) (ha : a ∈ S) (hne : a ≠ b) : a < b := by
    have := hs a ha
    omega
  obtain ⟨a,ha,hnd⟩ := hp b (two b hb)
  have hlt : a < b := smaller a ha (fun h => hnd (by rw [h]))
  by_contra h
  have force (d : ℤ) (hd : d ∈ S) (hlt : d < b) : d = 2*q-1 ∧ b = 2*q+1 := by
    by_contra hn
    exact h (strictPair hq hmax hb hs hp hd hlt (two d hd) hn)
  obtain ⟨hx,hy⟩ := force a ha hlt
  apply hneq
  apply Set.ext
  intro d
  change d ∈ S ↔ d = 2*q-1 ∨ d = 2*q+1
  constructor
  · intro hd
    by_cases hdb : d = b
    · exact Or.inr (hdb.trans hy)
    · exact Or.inl (force d hd (smaller d hd hdb)).1
  · rintro (hd|hd)
    · rwa [hd, ← hx]
    · rwa [hd, ← hy]

theorem simultaneous (hq : 6 ≤ q) (hp : Primitive S)
    (hbound : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 2*q+2) :
    Covers S (2*q-1) (4*q^2-2*q-1) ∧ (Strict S q ↔ S ≠ neighbors q) := by
  by_cases hn : S = neighbors q
  · subst S
    refine ⟨⟨_,_,reachNeighbors (by omega),le_rfl,le_rfl⟩, ?_,fun he => (he rfl).elim⟩
    rintro ⟨l,w,h,hl,_⟩
    have := lowerNeighbors (by omega) h
    omega
  have hh := strictlyBelow hq hp hbound hn
  refine ⟨?_, fun _ => hn, fun _ => hh⟩
  obtain ⟨l,w,h,hl,hw⟩ := hh
  exact ⟨l,w,h,by omega,by omega⟩

end OddSource
