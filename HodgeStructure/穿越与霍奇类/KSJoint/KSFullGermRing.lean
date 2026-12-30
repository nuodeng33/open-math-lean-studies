import KSFullGermDivision

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

abbrev All := Germ (𝓝 (0:V)) ℂ

def holomorphic : Subring All where
  carrier := {g | ∃ f : V → ℂ, good f ∧ (f : All) = g}
  one_mem' := ⟨_,const 1,rfl⟩
  zero_mem' := ⟨_,const 0,rfl⟩
  add_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_,add h k,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_,mul h k,rfl⟩
  neg_mem' := by rintro _ ⟨f,h,rfl⟩;exact ⟨_,neg h,rfl⟩

abbrev R := ↥holomorphic

def mk {f : V → ℂ} (h : good f) : R := ⟨(f:All),f,h,rfl⟩
def X (i : I) : R := mk (component i)

theorem presents (p : R) : ∃ f : V → ℂ, ∃ h : good f, mk h = p := by
  obtain ⟨f,h,e⟩ := p.property
  exact ⟨f,h,Subtype.ext e⟩

theorem equal {f g : V → ℂ} {a : good f} {b : good g} :
    mk a = mk b ↔ f =ᶠ[𝓝 0] g := by
  rw [←Subtype.val_inj]
  exact Germ.coe_eq

theorem mk_add {f g : V → ℂ} (a : good f) (b : good g) :
    mk (add a b) = mk a + mk b := rfl

theorem mk_mul {f g : V → ℂ} (a : good f) (b : good g) :
    mk (mul a b) = mk a * mk b := rfl

theorem mk_sub {f g : V → ℂ} (a : good f) (b : good g) :
    mk (sub a b) = mk a - mk b := rfl

theorem mk_neg {f : V → ℂ} (a : good f) : mk (neg a) = -mk a := rfl

theorem mk_one : mk (const 1) = 1 := rfl
theorem mk_zero : mk (const 0) = 0 := rfl

theorem limit (A : V →L[ℂ] V) : Tendsto A (𝓝 (0:V)) (𝓝 0) := by
  have h := A.continuous.continuousAt (x:=0)
  rw [ContinuousAt,map_zero] at h
  exact h

def pull (A : V →L[ℂ] V) : R →+* R where
  toFun p := ⟨p.val.compTendsto A (limit A),by
    obtain ⟨f,h,hf⟩ := p.property
    rw [←hf]
    exact ⟨_,comp h A,rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presents p
    obtain ⟨_,_,rfl⟩ := presents q
    rfl
  map_mul' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presents p
    obtain ⟨_,_,rfl⟩ := presents q
    rfl

theorem pull_mk (A : V →L[ℂ] V) {f : V → ℂ} (h : good f) :
    pull A (mk h) = mk (comp h A) := rfl

theorem monic (i : I) (p : R) (e : X i * p = 0) : p=0 := by
  obtain ⟨f,h,rfl⟩ := presents p
  have u := equal.mp (show mk (mul (component i) h) = mk (const 0) from e)
  exact (equal (a:=h) (b:=const 0)).mpr (cancel i h u)

end
end KSGerm