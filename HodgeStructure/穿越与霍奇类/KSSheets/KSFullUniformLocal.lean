import KSFullHomotopyRetracts

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

/-- One neighbourhood works for all coordinates. No interchange of
the product and the stalk is made. -/
def uniform (f : V → J → ℂ) := ∀ᶠ z in 𝓝 0, ∀ j, goodAt (fun t => f t j) z

theorem constant (a : J → ℂ) : uniform (fun _ => a) :=
  Eventually.of_forall fun _ _ => ⟨contDiffAt_const,differentiableAt_const _⟩

variable {f g : V → J → ℂ}

theorem uniform.add (h : uniform f) (k : uniform g) : uniform (f+g) := by
  filter_upwards [h,k] with z p q
  exact fun j => ⟨(p j).1.add (q j).1,(p j).2.add (q j).2⟩

theorem uniform.neg (h : uniform f) : uniform (-f) := by
  filter_upwards [h] with z p
  exact fun j => ⟨(p j).1.neg,(p j).2.neg⟩

theorem uniform.sub (h : uniform f) (k : uniform g) : uniform (f-g) := by
  filter_upwards [h,k] with z p q
  exact fun j => ⟨(p j).1.sub (q j).1,(p j).2.sub (q j).2⟩

theorem uniform.mul (h : uniform f) (k : uniform g) : uniform (f*g) := by
  filter_upwards [h,k] with z p q
  exact fun j => ⟨(p j).1.mul (q j).1,(p j).2.mul (q j).2⟩

theorem uniform.one (h : uniform f) (j : J) : KSGerm.good (fun z => f z j) :=
  h.mono fun _ e => e j

theorem along {t : V → ℂ} (h : KSGerm.good t) : uniform (J:=J) (fun z _ => t z) :=
  h.mono fun _ e _ => e

abbrev All (J : Type) := Germ (𝓝 (0:V)) (J → ℂ)

def ring (J : Type) : Subring (All J) where
  carrier := {u | ∃ f : V → J → ℂ, uniform f ∧ (f:All J) = u}
  zero_mem' := ⟨_,constant 0,rfl⟩
  one_mem' := ⟨_,constant 1,rfl⟩
  add_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩; exact ⟨_,h.add k,rfl⟩
  mul_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩; exact ⟨_,h.mul k,rfl⟩
  neg_mem' := by rintro _ ⟨_,h,rfl⟩; exact ⟨_,h.neg,rfl⟩

abbrev R (J : Type) := ↥(ring J)

def mk (h : uniform f) : R J := ⟨(f:All J),f,h,rfl⟩

theorem presents (x : R J) : ∃ f, ∃ h : uniform f, mk h = x := by
  obtain ⟨f,h,r⟩ := x.property
  exact ⟨f,h,Subtype.ext r⟩

theorem equal {h : uniform f} {k : uniform g} :
    mk h = mk k ↔ f =ᶠ[𝓝 0] g := by
  rw [←Subtype.val_inj]
  exact Germ.coe_eq

theorem mk_add (h : uniform f) (k : uniform g) : mk (h.add k) = mk h + mk k := rfl
theorem mk_mul (h : uniform f) (k : uniform g) : mk (h.mul k) = mk h * mk k := rfl
theorem mk_sub (h : uniform f) (k : uniform g) : mk (h.sub k) = mk h - mk k := rfl
theorem mk_one : mk (constant (1:J → ℂ)) = 1 := rfl
theorem mk_zero : mk (constant (0:J → ℂ)) = 0 := rfl

end
end KSUniform