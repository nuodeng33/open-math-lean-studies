module

public import MAISDecayGap

@[expose] public section

/-! Linear coordinates of the weak mixed-gate face. Validity here is
just counting and signs; no optimality or dynamical assertion. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set
open scoped Classical

def freq (A : S5 → Prop) := ∑ a, if A a then (1:ℝ) else 0

namespace Cell
variable {j : Cell}

structure Regular (j : Cell) : Prop where
  good : j.Good
  ca : freq j.A = 120 * j.q
  cb : freq j.B = 120 * j.q
  cd : freq j.D = 120 * j.q

private theorem outside {A : S5 → Prop} (h : freq A = 120*j.q) (hj : j.Good) :
    ∃ x, ¬A x := by
  by_contra! ho
  simp [freq,ho,order_s5] at h
  linarith [hj.2.1]

def xu (j : Cell) (t s : ℝ) (a : S5) := if j.A a then (t+s)/2 else (s-t)/2
def xv (j : Cell) (t s : ℝ) (b : S5) := if j.B b then (t-s)/2 else -(t+s)/2

theorem face_coords (hj : j.Regular) {u v : S5 → ℝ}
    (h : ∀ a b, j.u a + j.v b = 0 → u a + v b = 0)
    {a b : S5} (ha : j.A a) (hb : j.B b) :
    u = j.xu (u a + v b) (u a - v b) ∧ v = j.xv (u a + v b) (u a - v b) := by
  obtain ⟨x,hx⟩ := outside hj.ca hj.good
  obtain ⟨y,hy⟩ := outside hj.cb hj.good
  constructor
  · funext x'
    by_cases h' : j.A x'
    · simp only [xu,h',if_true]
      linarith only [h a y (by simp [Cell.u,Cell.v,ha,hy]), h x' y (by simp [Cell.u,Cell.v,h',hy])]
    · simp only [xu,h',if_false]
      linarith only [h x' b (by simp [Cell.u,Cell.v,h',hb])]
  · funext y'
    by_cases h' : j.B y'
    · simp only [xv,h',if_true]
      linarith only [h x b (by simp [Cell.u,Cell.v,hx,hb]),h x y' (by simp [Cell.u,Cell.v,hx,h'])]
    · simp only [xv,h',if_false]
      linarith only [h a y' (by simp [Cell.u,Cell.v,ha,h'])]

theorem freq_sum {A : S5 → Prop} (h : freq A = 120*j.q) (x y : ℝ) :
    (∑ a, if A a then x else y) = 120*j.q*(x-y)+120*y := by
  have he (a) : (if A a then x else y) = (if A a then (1:ℝ) else 0)*(x-y)+y := by
    split_ifs <;> ring
  unfold freq at h
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,h,Finset.sum_const,
    Finset.card_univ,order_s5,nsmul_eq_mul,Nat.cast_ofNat]

theorem inputs (hj : j.Regular) (t s t' s' : ℝ) :
    (∑ a, j.xu t s a * j.xu t' s' a) + (∑ b, j.xv t s b * j.xv t' s' b) =
    60 * (t*t' + s*s') := by
  have h (A : Prop) [Decidable A] (x y z w : ℝ) :
      (if A then x else y)*(if A then z else w) = if A then x*z else y*w := by split_ifs <;> rfl
  simp only [xu,xv,h]
  rw [freq_sum hj.ca,freq_sum hj.cb]
  ring

/-- The vector d satisfies w*=t*d and has squared length g/2. -/
def d (j : Cell) (c : S5) := j.L/2*j.dir c

theorem d_sum (hj : j.Regular) : ∑ c, j.d c = 0 := by
  have hd := hj.cd
  unfold freq at hd
  simp only [d,dir,← Finset.mul_sum,Finset.sum_sub_distrib,hd,Finset.sum_const,
    Finset.card_univ,order_s5,nsmul_eq_mul,Nat.cast_ofNat,sub_self,mul_zero]

theorem d_sq (hj : j.Regular) : ∑ c, j.d c * j.d c = 60 := by
  have h (c : S5) : j.d c * j.d c =
      if j.D c then j.L^2/4 * (1-j.q)^2 else j.L^2/4 * j.q^2 := by
    unfold d dir
    split_ifs <;> ring
  simp only [h]
  rw [freq_sum hj.cd]
  have hq := hj.good.1
  have hu := sub_pos.mpr hj.good.2.1
  rw [L, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Cell

variable {J : Type} [Fintype J] {C : J → Cell}

abbrev Plane (J : Type) := (J → ℝ) × (J → ℝ) × (J → S5 → ℝ)

def liftPlane (C : J → Cell) (p : Plane J) : Weights J S5 :=
  (fun j => (C j).xu (p.1 j) (p.2.1 j),fun j => (C j).xv (p.1 j) (p.2.1 j),p.2.2)

def initial (C : J → Cell) : Plane J :=
  (fun j => 2*(C j).h,0,fun j => (C j).w)

omit [Fintype J] in
theorem lifted_initial (C : J → Cell) : liftPlane C (initial C) = network C := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j a
    simp only [liftPlane,initial,network,Cell.xu,Cell.u,Pi.zero_apply]
    split_ifs <;> ring
  · funext j b
    simp only [liftPlane,initial,network,Cell.xv,Cell.v,Pi.zero_apply]
    split_ifs <;> ring

omit [Fintype J] in
theorem plane_section (hc : ∀ j, (C j).Regular) :
    ∃ P : Weights J S5 → Plane J, Continuous P ∧ P (network C) = initial C ∧
      ∀ z, mixedMap (network C) z = 0 → liftPlane C (P z) = z := by
  choose a ha using fun j => (hc j).good.2.2.2.1
  choose b hb using fun j => (hc j).good.2.2.2.2
  let P := fun z : Weights J S5 => ((fun j => z.1 j (a j) + z.2.1 j (b j)),
    (fun j => z.1 j (a j) - z.2.1 j (b j)), z.2.2)
  refine ⟨P, by unfold P; fun_prop, ?_,?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j; simp [P,network,Cell.u,Cell.v,ha,hb,initial,two_mul]
    · funext j; simp [P,network,Cell.u,Cell.v,ha,hb,initial]
  · intro z hz
    have h (j) := Cell.face_coords (u:=z.1 j) (v:=z.2.1 j) (hc j)
      (fun x y h => (mixed_eq (hz.trans (mixed_self _).symm)
        (i:=j) (a:=x) (b:=y) h).trans h) (ha j) (hb j)
    exact Prod.ext (funext fun j => (h j).1.symm) (Prod.ext (funext fun j => (h j).2.symm) rfl)

theorem pairing_plane (hc : ∀ j, (C j).Regular) (p v : Plane J) :
    parameterPair (liftPlane C p) (liftPlane C v) =
      ∑ j, (60 * (p.1 j*v.1 j+p.2.1 j*v.2.1 j) + ∑ c, p.2.2 j c*v.2.2 j c) := by
  unfold parameterPair liftPlane
  exact Finset.sum_congr rfl fun j _ => congrArg (· + _) (Cell.inputs (hc j) _ _ _ _)

#print axioms Cell.d_sq
#print axioms pairing_plane
#print axioms plane_section
end
end MAIS.CosetSelection
