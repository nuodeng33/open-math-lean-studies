module

public import WitnessSampling.Greedy

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

/-- h value slots and r disjoint ordered A-pairs. Repetitions in
the h-tuple of values are harmless and need not be recorded later. -/
def Certificate (A D : Finset ℤ) (h r : ℕ) : Prop :=
  ∃ (z : Fin h → ℤ) (g : Fin r × Bool → ℤ) (p : Fin r → Edge h),
    (∀ i, z i ∈ D) ∧ (∀ i, g i ∈ A) ∧ Function.Injective g ∧
    ∀ i, g (i,false)-g (i,true) = z (p i).2-z (p i).1

lemma certificate_of_kept (f : Draw h D) {r : ℕ} (big : 6*r ≤ (kept A R f).card) :
    Certificate A D h r := by
  obtain ⟨g,hg,inj⟩ := greedy _ (Subset.refl _) big
  refine ⟨fun i => (f i).val,read g,fun i => (g i).1,fun i => (f i).property,?_,inj,?_⟩
  · rintro ⟨i,t⟩
    obtain ⟨ha,hb,_⟩ := quad_mem.mp
      (mem_filter.mp (pool_mem.mp (mem_filter.mp (hg i)).1).2).1
    cases t
    · exact ha
    exact hb
  intro i
  obtain ⟨⟨hd,he⟩,eq⟩ := assigned (hg i)
  change (g i).2.1.1-(g i).2.1.2 =
    (f (g i).1.2).val-(f (g i).1.1).val
  omega

/-- SUMSET-WITNESSES, finite deterministic extraction, with
the light threshold R left free. -/
theorem extraction (size : A.card = D.card) (large : 3 ≤ h) {M : ℕ}
    (mult : sparse A M) (heavy : 2*D.card*M ≤ R^2)
    (collisions : 16*h^2*R ≤ D.card) (bad : 17*(A+D).card < D.card^2) :
    Certificate A D h (h^2) := by
  have pos : 0 < D.card := Nat.pos_of_ne_zero fun z => by rw [z] at bad;omega
  have := Finset.nonempty_coe_sort.mpr (card_pos.mp pos)
  have count := many size rfl mult heavy bad
  obtain ⟨f,good⟩ := sample large collisions count.le
  exact certificate_of_kept f good

/-- One explicit polynomial size threshold suffices. -/
theorem polynomial (size : A.card = D.card) (large : 3 ≤ h) {M : ℕ}
    (mult : sparse A M) (room : 2048*h^4*M ≤ D.card)
    (bad : 17*(A+D).card < D.card^2) : Certificate A D h (h^2) := by
  let L := D.card/(16*h^2)
  have large' : 16*h^2*L ≤ D.card := Nat.mul_div_le _ _
  have need : 2*D.card*M ≤ L^2 := by
    by_cases hz : M = 0
    · rw [hz,mul_zero];omega
    have pm : 0 < M := Nat.pos_of_ne_zero hz
    have den : 0 < 16*h^2 := by positivity
    have base : 2*(16*h^2) ≤ D.card := by
      apply le_trans _ room
      have a : h^2 ≤ h^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have b := Nat.le_mul_of_pos_right (2048*h^4) pm
      linarith only [b,a,Nat.zero_le (h^4)]
    have bound : D.card ≤ 2*(16*h^2)*L := by
      have b := Nat.lt_mul_div_succ D.card den
      rw [Nat.mul_succ] at b
      unfold L
      linarith only [base,b]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*(16*h^2))^2 by positivity)
    linarith only [Nat.mul_le_mul_left D.card room,Nat.pow_le_pow_left bound 2]
  exact extraction size large mult need large' bad

end
end MultiplicationBudget.WitnessSampling
