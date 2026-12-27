module

public import LogRank.MirrorRate
public import LogRank.SampleSections

/-!
Transfer of rank retention to a product with no hypothesis that
the large row set factors. Absolute loss fractions add, at the
cost of one bit of density between successive levels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

open ProductGrowth Matrix Finset
variable {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
    {m j k b c : ℕ} {f : X → Y → Bool} {g : T → Z → Bool}

def Keeps (f : X → Y → Bool) (m j b : ℕ) : Prop :=
  ∀ F : Finset X, Fintype.card X ≤ 2^b*F.card →
    m*(bitMatrix f).rank ≤ m*(bitMatrix (strip f F)).rank + j*(bitMatrix f).rank

omit [Fintype Y] in
theorem Keeps.weaken (h : Keeps f m j b) (hc : c ≤ b) : Keeps f m j c :=
  fun F hf => h F (hf.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hc)))

theorem keeps_of_stable {a d : ℕ} (h : Stable f d a)
    (hr : 2 ≤ (bitMatrix f).rank) (hm : 0 < m) (ha : 2*m*(b+1) ≤ a) :
    Keeps f (2*m) 1 b := by
  intro A hA
  have hl := Exceptional.locked_of_stable h hr hm ha A (by rwa [Nat.mul_comm A.card])
  rw [Thin,Sparse.le_retain (Nat.mul_pos (by decide) hm)] at hl
  omega

private theorem transfer_numbers {r s u v w : ℕ}
    (hx : m*r ≤ m*u+j*r) (hy : m*s ≤ m*v+k*s)
    (hu : u ≤ r) (hh : u*v ≤ w) :
    m*(r*s) ≤ m*w+(j+k)*(r*s) := by
  nlinarith only [Nat.mul_le_mul_right s hx,Nat.mul_le_mul_left u hy,
    Nat.mul_le_mul_left (k*s) hu,Nat.mul_le_mul_left m hh]

theorem Keeps.product [Nonempty T] (h : Keeps f m j (b+1)) (q : Keeps g m k (b+1)) :
    Keeps (table f g) m (j+k) b := by
  classical
  intro F hF
  rw [Fintype.card_prod] at hF
  obtain ⟨A,ha,hb⟩ := Sample.many_sections F (fun x t => (x,t) ∈ F) hF (fun _ hv => hv)
  have hx := h A (by rwa [pow_succ'])
  let P := fun v : ℕ => m*(bitMatrix g).rank ≤ m*v+k*(bitMatrix g).rank
  have he : ∃ v, P v := ⟨_,Nat.le_add_right _ _⟩
  have ht : (bitMatrix (strip f A)).rank*Nat.find he ≤
      (bitMatrix (strip (table f g) F)).rank := by
    apply fiber_lower f g F A le_rfl
    intro x hxa
    obtain ⟨B,hB,hb'⟩ := hb _ hxa
    exact ⟨B,Nat.find_min' he (q B (by rwa [pow_succ'])),hb'⟩
  rw [rank_table]
  exact transfer_numbers hx (Nat.find_spec he)
    (rank_pullInputs f (Subtype.val : ↥A → X) id) ht

theorem keeps_mirror [Nonempty Y] (h : Keeps f m 1 (b+1))
    (q : Keeps (Function.swap f) m 1 (b+1)) : Keeps (mirror f) m 2 b := by
  intro A hA
  have he := h.product q A hA
  rw [rank_table,swap_rank f,← pow_two] at he
  rw [rank_mirror]
  have ht : (bitMatrix (strip (table f (Function.swap f)) A)).rank ≤
      (bitMatrix (strip (mirror f) A)).rank :=
    rank_pullInputs (strip (mirror f) A) id Prod.swap
  exact he.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)

end LogRank.Dilute
