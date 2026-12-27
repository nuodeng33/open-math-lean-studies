import SixthBranchJetSides
import SixthBranchGrade
import SixthBranchCertificate
import Mathlib.Tactic.IntervalCases

/-! Both extra face equalities follow from the two ordinary initial
forms. The checks on the original packed rows are independent of the
field of constants. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial RatJet RatJet.Sixth RatJet.Sixth.Solution
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 46000
variable {K : Type} [Field K] [CharZero K]

theorem on_initial (b : ℕ → K) (r : RP) (w : Column ℕ) (g : ℕ) :
    homPart w g (initial b r)=initial b (Grade.pick (pack 0 w) g r) := by
  let f := (Polynomial.C : Plane K →+* Polynomial (Plane K)).comp C
  have e : pack (f ∘ b) (raised w Polynomial.X (Polynomial.C ∘ X)) =
      Grade.up (pack 0 w) (pack (C ∘ b) X) := by
    funext j
    unfold Grade.up
    by_cases hj : j<10
    · simp [pack,hj,raised]
    by_cases he : j=13
    · simp [pack,he,raised]
    · simp [pack,hj,he,f]
  rw [homPart,initial_eval,e,Grade.picked]
  rfl

theorem first_mask : ∀ i : Fin 11,
    Grade.pick (pack 0 firstWeight) (order i) (First.table.row i)=
      Grade.pick Grade.passive 0 (First.table.row i) := by
  decide +kernel

theorem first_projection (b : ℕ → K) (i : Fin 11) :
    homPart firstWeight (order i) (initial b (First.table.row i))=
      initial 0 (First.table.row i) := by
  rw [on_initial,first_mask,initial,Grade.passive_zero,initial]
  have e : (C : K →+* Plane K) ∘ (0 : ℕ → K)=0 := by funext j;simp
  rw [e]

theorem jump_weight : pack 0 extra=Boundary.jump := by
  funext j
  by_cases h : j<10
  · interval_cases j <;> rfl
  by_cases h' : j=13
  · subst j
    rfl
  rw [pack,dite_eq_right h,ite_eq_right h']
  unfold Boundary.jump
  rw [ite_eq_right h',ite_eq_right (by omega)]
  rfl

theorem jump_index : ∀ n j k, Grade.mass (pack 0 extra) n j k=Boundary.height n j k
  | 0,_,_ => rfl
  | n+1,j,k => by rw [Grade.mass,jump_index n _ _,Boundary.height,jump_weight]

theorem deep_projection (b : ℕ → K) (i : Fin 11) :
    homPart extra (Boundary.gain i) (initial b (Deep.table.row i))=
      initial b (Boundary.common i) := by
  rw [on_initial]
  simp only [Grade.pick,Boundary.common,jump_index]

omit [CharZero K] in
theorem infinity_slice {p : Block K} {w k : Column ℕ} (l : lower p w k) (i : Fin 11) :
    Hull.atOrigin (far p w k) i=homPart w (k i) ((jet (p i) w 1).coeff (k i)) := by
  rw [infinity_jet l,filter_jet,jet_coeff]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : total w d=k i
  · unfold total at h
    by_cases e : d 11=0
    · have a : level w d=k i := by omega
      simp only [total,e,Nat.add_zero,a,ite_true,and_self,map_zero,pow_zero,mul_one]
    · have a : level w d≠k i := by omega
      simp [total,h,e,a]
  · rw [ite_eq_right h,ite_eq_right (fun a => h a.1)]

theorem outer_face {p : Block K} {b : ℕ → K} (l : lower p firstWeight order)
    (t : ∀ i, (jet (p i) firstWeight 1).coeff (order i)=initial b (First.table.row i))
    (i : Fin 11) : Hull.atOrigin (far p firstWeight order) i=initial 0 (First.table.row i) := by
  rw [infinity_slice l,t,first_projection]

theorem middle_face {p : Block K} {b : ℕ → K} (l : lower p firstWeight order)
    (t : ∀ i, (jet (p i) secondWeight 1).coeff (deepOrder i)=initial b (Deep.table.row i))
    (i : Fin 11) : Hull.atOrigin (seam p firstWeight order extra Boundary.gain) i=
      initial b (Boundary.common i) := by
  rw [common_jet l,←second_is_shifted,←order_is_shifted,t,deep_projection]

#print axioms first_mask
#print axioms first_projection
#print axioms deep_projection
#print axioms outer_face
#print axioms middle_face
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
