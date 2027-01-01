import ContactEdge

namespace TwinContact
variable {R : Type*} [CommRing R] {q : ℕ}

theorem balance (x h : R) (hq : 2≤q) (i : ℕ) (hu : i<2*q-1) :
    diagY x h q i * diagD h q i + incoming x h q i =
    diagD h q i * diagY x h q i + outgoing x h q i := by
  by_cases h₀ : i=0
  · have d : level q i=1 := by unfold level;omega
    unfold diagY
    rw [d]
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [diagD,incoming,outgoing,turn,h₀,show 1≤q by omega,show 2<2*q by omega]
    ring
  by_cases h₁ : i+2=2*q
  · have d : level q i=1 := by unfold level;omega
    unfold diagY
    rw [d]
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [diagD,incoming,outgoing,turn,h₁,show 0<i by omega,show ¬i+1≤q by omega]
    ring
  simp [diagD,incoming,outgoing,h₀,h₁,show 0<i by omega,show i+2<2*q by omega]

theorem balance_full (x h : R) (hq : 2≤q) :
    slots (2*q-1) (diagY x h q) * slots _ (diagD h q) +
        up _ (leftQ x h q) * down _ (rightP x h q) =
    slots _ (diagD h q) * slots _ (diagY x h q) +
        down _ (rightP x h q) * up _ (leftQ x h q) := by
  rw [calc_in,calc_out]
  apply Matrix.ext
  intro i j
  by_cases he : i=j
  · subst j
    simpa [slot_mul,at_slot] using balance x h hq i i.isLt
  · simp [slot_mul,at_slot,he]

theorem thick_square (x h : R) (q : ℕ) :
    slots (2*q-1) (diagY x h q) * slots _ (diagY x h q) =
       (h*x^(2*q)) • (1:Big R (2*q-1)) := by
  apply Matrix.ext
  intro i j
  by_cases he : i=j
  · subst j
    simp [slot_mul,at_slot,square_y]
  · simp [slot_mul,at_slot,he,Matrix.one_apply_ne he]

end TwinContact
