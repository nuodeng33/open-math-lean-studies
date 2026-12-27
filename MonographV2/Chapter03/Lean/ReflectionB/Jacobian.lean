module

public import ReflectionB.GenericParity

/-! Polynomial Jacobian tested on the full raw gates at all 33 interpolation nodes. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {A B : Type} [CommRing A] [CommRing B]

def direction (w : Slots A) (j i : Fin 33) : Jet A :=
  ⟨w i,if i=j then 1 else 0⟩

def samples (w : Slots A) : Matrix (Fin 33) (Fin 33) A :=
  fun i j => (program (direction w j) ⟨0,0⟩ ⟨1,0⟩ ⟨i.val,0⟩).slope

lemma samples_map (f : A →+* B) (w : Slots A) :
    f.mapMatrix (samples w) = samples (f ∘ w) := by
  ext i j
  have h := program_map (mapJet f)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      exact ⟨map_add f _ _,map_add f _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul f _ _,?_⟩
      change f (a.val*b.slope + a.slope*b.val) = f a.val * f b.slope + f a.slope * f b.val
      simp)
    (direction w j) ⟨0,0⟩ ⟨1,0⟩ ⟨(i.val:A),0⟩
  have hp : mapJet f ∘ direction w j = direction (f ∘ w) j := by
    funext k
    by_cases h : k=j <;> simp [mapJet,direction,h,Function.comp_apply]
  rw [hp] at h
  simpa only [samples,mapJet,map_natCast,map_zero,map_one] using! congrArg Jet.slope h

def jacobian : MP 33 := (samples (MvPolynomial.X : Slots (MP 33))).det

lemma specializes [Algebra ℚ A] (w : Slots A) :
    aeval w jacobian = (samples w).det := by
  let f : MP 33 →+* A := (aeval w).toRingHom
  have hx : f ∘ (MvPolynomial.X : Slots (MP 33)) = w := funext fun i => aeval_X w i
  change f (samples _).det = _
  rw [RingHom.map_det,samples_map,hx]

theorem jacobian_ne : jacobian ≠ 0 := by
  let w : Slots ℝ := fun i => (point false i : ℝ)
  have hd : (samples w).det ≠ 0 := OrderedB.lift_real false (sample_unit false)
  exact fun h => hd (by rw [← specializes,h,map_zero])

theorem generic_regular :
    ∃ p : MP 33, p ≠ 0 ∧ ∀ y : Slots ℂ, aeval y p ≠ 0 →
      Finite (Fiber y) ∧ Nat.card (Fiber y) = N ∧
        ∀ w : Fiber y, (samples w.val).det ≠ 0 := by
  obtain ⟨p,hp,h⟩ := generic_degree
  obtain ⟨q,hq,h'⟩ := guard jacobian jacobian_ne
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  intro y hy
  rw [map_mul] at hy
  exact ⟨(h y (left_ne_zero_of_mul hy)).1,(h y (left_ne_zero_of_mul hy)).2,
    fun w => by rw [← specializes];exact h' _ (right_ne_zero_of_mul hy) w.val w.property⟩

end
end MultiplicationBudget.ReflectionB
