import NodeJumpGraph

/-! A nonzero ideal, stable under the same adjoint element, fills its factor. -/

namespace NodeJump
variable {I K : Type*} [Fintype I] [Field K]

def TraceFree (L : Set (Tables I K)) : Prop :=
  ∀ x ∈ L, ∑ i : I, x (i,i) = 0

def Absorb (L J : Set (Tables I K)) : Prop :=
  ∀ x ∈ J, ∀ y ∈ L, bracket x y ∈ J ∧ bracket y x ∈ J

def IsZero (L : Set (Tables I K)) : Prop := ∀ x ∈ L, x = 0

variable [DecidableEq I]

theorem expose {x : Tables I K} {i j : I}
    (ho : ∀ a b, a ≠ b → x (a,b) = 0) :
    bracket x (elt i j) (i,j) = x (i,i) - x (j,j) := by
  unfold bracket
  rw [Finset.sum_sub_distrib]
  have f1 : (∑ b : I, x (i,b) * elt i j (b,j)) = x (i,i) := by
    rw [Finset.sum_eq_single i]
    · simp [elt]
    · intro b _ h
      simp [ho _ _ h.symm]
    · simp
  have f2 : (∑ b : I, elt i j (i,b) * x (b,j)) = x (j,j) := by
    rw [Finset.sum_eq_single j]
    · simp [elt]
    · intro b _ h
      simp [ho _ _ h]
    · simp
  exact congrArg₂ (· - ·) f1 f2

omit [DecidableEq I] in
theorem scalar_zero [Nonempty I] [CharZero K] {x : Tables I K}
    (ho : ∀ a b, a ≠ b → x (a,b) = 0)
    (hd : ∀ a b, x (a,a) = x (b,b))
    (ht : ∑ i : I, x (i,i) = 0) : x = 0 := by
  funext p
  obtain ⟨a,b⟩ := p
  by_cases h : a = b
  · subst b
    have hconst : (fun i : I => x (i,i)) = (fun _ : I => x (a,a)) := by
      funext i
      exact hd i a
    have hz : (Fintype.card I : K) * x (a,a) = 0 := by
      have hs := congrArg (fun f : I → K => ∑ i : I, f i) hconst
      simpa [nsmul_eq_mul] using hs.symm.trans ht
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  exact ho a b h

theorem find_off [Nonempty I] [CharZero K] {L J : Set (Tables I K)}
    (hl : ContainsSL L) (ht : TraceFree J) (ha : Absorb L J) (hn : ¬ IsZero J) :
    ∃ i j : I, i ≠ j ∧ ∃ x ∈ J, x (i,j) ≠ 0 := by
  by_contra! hh
  apply hn
  intro x hx
  have ho : ∀ a b, a ≠ b → x (a,b) = 0 := fun a b h => hh a b h x hx
  apply scalar_zero ho _ (ht x hx)
  intro a b
  by_cases h : a = b
  · exact congrArg (fun i => x (i,i)) h
  apply sub_eq_zero.mp
  rw [← expose ho]
  exact hh a b h _ (ha x hx _ (hl a b h).1).1

theorem spread {L J : Set (Tables I K)} (hl : ContainsSL L)
    (ha : Absorb L J) {i j : I} (he : elt i j ∈ J)
    {a b : I} (haj : a ≠ j) (hab : a ≠ b) : elt a b ∈ J := by
  have hmid : elt a j ∈ J := by
    by_cases h : a = i
    · exact h.symm ▸ he
    rw [← comm_step i haj]
    exact (ha _ he _ (hl a i h).1).2
  by_cases h : b = j
  · exact h.symm ▸ hmid
  rw [← comm_step j hab]
  exact (ha _ hmid _ (hl j b (Ne.symm h)).1).1

theorem diagonal {L J : Set (Tables I K)} (hl : ContainsSL L)
    (ha : Absorb L J) (h : ∀ a b : I, a ≠ b → elt a b ∈ J) :
    ContainsSL J := by
  intro a b hab
  refine ⟨h a b hab,?_⟩
  rw [← comm_diag]
  exact (ha _ (h _ _ hab) _ (hl b a hab.symm).1).1

variable {A G : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [AddCommGroup G]

theorem fill_ideal [CharZero K] {b : (Slot A → ℤ) →+ G} {ρ : G → K}
    (hb : Complete b) (hr : Faithful ρ)
    {L J : Set (Tables (Slot A) K)} (hl : ContainsSL L)
    (ha : Absorb L J) (ht : TraceFree J)
    (hj : Lin J) (hv : Stable J (ratio b ρ))
    (hn : ¬ IsZero J) : ContainsSL J := by
  obtain ⟨i,j,hij,hx⟩ := find_off hl ht ha hn
  have he := isolate hb hr hj hv hij hx
  apply diagonal hl ha
  intro a c hac
  by_cases h : a = j
  · obtain ⟨k,hk,hj'⟩ := miss i j i.1
    have hki : (i.1,k) ≠ i := by
      intro e
      rw [e] at hk
      simp [unitAt] at hk
    have hkj : (i.1,k) ≠ j := by
      intro e
      rw [e] at hj'
      simp [unitAt] at hj'
    have hai : a ≠ i := h ▸ hij.symm
    exact spread hl ha (spread hl ha he hkj hki) hai hac
  exact spread hl ha he h hac

end NodeJump
