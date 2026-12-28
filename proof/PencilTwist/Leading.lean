module

public import PencilTwist.Equation

@[expose] public section

namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

/- The common scale has three factors. The first two clear (c,p) and
(l,j) respectively. The last accounts for a larger pole of (x,y). -/
def cleared {R : Type} [CommRing R] (a b A B u i v o c p l j x y r s k : R) : R :=
  ((A*s^2+120*q l j)*d c p +
   (30*a*c*r+240*a*p*r-54*a^2*r^2+12*b*r^2)*q l j +
   12*(a*r-c)*(l*u-2*j*i)*r*s - 12*(l*v-2*j*o)*r^2*s +
   A*(-2*c*a*r+2*p*a*r-3*a^2*r^2+4*b*r^2)*s^2 +
   3*B*(c*r+a*r^2)*s^2 + 4*q u i*r^2*s^2)*k^2 - 36*q x y

theorem clearing_identity {R : Type} [CommRing R] (a b A B u i v o c p l j x y r s k : R) :
    potential a b A B u i v o c p l j x y * (r*s*k)^2 =
      cleared a b A B u i v o (c*r) (p*r) (l*s) (j*s) (x*(r*s*k)) (y*(r*s*k)) r s k := by
  unfold potential cleared q d
  ring

theorem clearing_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b A B u i v o c p l j x y r s k : R) :
    φ (cleared a b A B u i v o c p l j x y r s k) =
      cleared (φ a) (φ b) (φ A) (φ B) (φ u) (φ i) (φ v) (φ o)
        (φ c) (φ p) (φ l) (φ j) (φ x) (φ y) (φ r) (φ s) (φ k) := by
  simp only [cleared,q,d,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

variable {K : Type} [Field K] [CharZero K]

def NoA (A : K) : Prop :=
  ∀ c p l j x y, c ≠ 0 ∨ p ≠ 0 → (A+120*q l j)*d c p ≠ 36*q x y

def NoB (a b : K) : Prop :=
  ∀ c p x y, rightB a b c p ≠ 36*q x y

theorem survives (h : Anisotropic K) (a b A B u i v o c p l j x y r s k : K)
    (hA : NoA A) (hb : NoB a b)
    (hr : (r = 0 ∧ (c ≠ 0 ∨ p ≠ 0)) ∨ r = 1)
    (hs : (s = 0 ∧ (l ≠ 0 ∨ j ≠ 0)) ∨ s = 1)
    (hk : (k = 0 ∧ (x ≠ 0 ∨ y ≠ 0)) ∨ k = 1)
    (active : r = 0 ∨ s = 0 ∨ k = 0) :
    cleared a b A B u i v o c p l j x y r s k ≠ 0 := by
  intro he
  rcases hk with ⟨rfl,hxy⟩|rfl
  · have hz : 36*q x y = 0 := by simpa [cleared] using he
    exact q_ne h x y hxy ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  rcases hr with ⟨rfl,hcp⟩|rfl <;> rcases hs with ⟨rfl,hlj⟩|rfl
  · have ht : 120*q l j*d c p = 36*q x y := by
      apply sub_eq_zero.mp
      simpa [cleared] using he
    obtain ⟨hl,hj,_⟩ := product_zero h _ _ _ _ _ _ hcp ht
    exact hlj.elim (· hl) (· hj)
  · apply hA c p l j x y hcp
    apply sub_eq_zero.mp
    simpa [cleared] using he
  · have hn := q_ne h l j hlj
    apply hb c p ((l*x-2*j*y)/q l j) ((l*y-j*x)/q l j)
    rw [q_quotient _ _ _ _ hn,←mul_div_assoc]
    apply (eq_div_iff hn).mpr
    unfold rightB
    simp [cleared] at he
    linear_combination he
  · simp at active

#print axioms clearing_identity
#print axioms survives
end
end MultiplicationBudget.PencilTwist
