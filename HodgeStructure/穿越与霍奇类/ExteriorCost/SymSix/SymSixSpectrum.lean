import SymSixOffsets

namespace SymCost

open ThreePerm

def nearTriple (L : ℕ) : ℤ := sixfold L / 6
noncomputable def nearSingle (L : ℕ) : ℤ := twofold L / 2 + correction L

theorem near_values (L : ℕ) :
    nearTriple L=(L.choose 3:ℤ) ∧ nearSingle L=(L:ℤ)*(L.choose 2:ℤ) := by
  obtain ⟨h₁,h₂⟩ := numerator L
  unfold nearTriple nearSingle
  rw [h₁,h₂,no_correction,add_zero,mul_assoc]
  omega

theorem near_positive (L : ℕ) :
    (nearTriple L≠0 ↔ 3 ≤ L) ∧ (nearSingle L≠0 ↔ 2 ≤ L) := by
  obtain ⟨h₁,h₂⟩ := near_values L
  rw [h₁,h₂]
  simp [Nat.choose_eq_zero_iff]
  omega

def mixedShape (p u v q : ℕ) : Prop :=
  p=0 ∧ q=0 ∧ ((u=3 ∧ v=0) ∨ (u=2 ∧ v=1))

def sideCount (σ : PermSix) (f : Fin 6 → ℕ) : Prop :=
   ∀ i, (3:ℤ)-2*(f i:ℤ)=alphaSix i * deltaSix σ i

theorem mixed_indices (σ : PermSix) (f : Fin 6 → ℕ) (hf : sideCount σ f)
    (i : Fin 6) :
    ThreePerm.accept (f i) i.val (σ i).val (decide (i.val<3))=true := by
  have he := hf i
  by_cases h : i.val<3
  · simp only [deltaSix,alphaSix,h,↓reduceIte,one_mul] at he
    rw [decide_eq_true h]
    exact (plus_offset _ _ _).mp he
  · simp only [deltaSix,alphaSix,h,↓reduceIte] at he
    rw [decide_eq_false h]
    apply (minus_offset _ _ _).mp
    linarith only [he]

/-- The only terms at lower near-top degrees are same-side mixed words
    and the two exceptional permutations. -/
theorem near_cases {L k p u v q : ℕ} (σ : PermSix)
    (hd : Defect L k p u v q (crossing σ)) (hk : k≤10*L)
    (ht : p=1 → ∀ i, deltaSix σ i=alphaSix i)
    (hm : u=1 → ∀ i, deltaSix σ i=1 ∨ deltaSix σ i= -1) :
    (mixedShape p u v q ∧
       ∃ a b : ThreePerm, a.indices=((σ 0).val,(σ 1).val,(σ 2).val) ∧
         b.indices=((σ 3).val-3,(σ 4).val-3,(σ 5).val-3)) ∨
    (k+1=10*L ∧ (σ=1 ∨ σ=Equiv.swap (2:Fin 6) 3)) := by
  have hw := defect_window hd
  rcases (show k+3=10*L ∨ k+1=10*L by omega) with h|h
  · obtain ⟨a,b,c,d,e⟩ := omissions_three hd h
    exact Or.inl ⟨⟨a,d,Or.inl ⟨b,c⟩⟩,when_straight σ e⟩
  · rcases omissions_one hd h with ⟨a,_,_,_,_⟩|⟨a,b,c,d,e⟩|⟨_,b,_,_,e⟩
    · exact Or.inr ⟨h,Or.inl (trivial_word _ (ht a))⟩
    · exact Or.inl ⟨⟨a,d,Or.inr ⟨b,c⟩⟩,when_straight σ e⟩
    · exact Or.inr ⟨h,Or.inr (crossing_word _ e (hm b))⟩

def lowerHit (L k : ℕ) : Prop :=
   (k+3=10*L ∧ nearTriple L≠0) ∨ (k+1=10*L ∧ nearSingle L≠0)

theorem lower_hit_iff (L k : ℕ) :
    lowerHit L k ↔ (k+3=10*L ∧ 3≤L) ∨ (k+1=10*L ∧ 2≤L) := by
  rw [lowerHit,(near_positive _).1,(near_positive _).2]

theorem first_hole (k : ℕ) : ¬lowerHit 1 k := by rw [lower_hit_iff];omega

theorem second_hole (k : ℕ) : lowerHit 2 k ↔ k=19 := by rw [lower_hit_iff];omega

theorem later_hit (L : ℕ) (h : 3≤L) : lowerHit L (10*L-3) := by rw [lower_hit_iff];omega

end SymCost
