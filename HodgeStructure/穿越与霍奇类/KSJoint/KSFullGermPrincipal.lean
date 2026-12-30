import KSFullGermRing

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open KSKoszul

def reduce (i : I) := pull (clip i)

theorem drop (i : I) : reduce i (X i) = 0 :=
  (equal (a:=comp (component i) (clip i)) (b:=const 0)).mpr
    (Eventually.of_forall (clipAt i))

theorem keep {i j : I} (e : j ≠ i) : reduce i (X j) = X j :=
  (equal (a:=comp (component j) (clip i)) (b:=component j)).mpr
    (Eventually.of_forall (off e))

theorem quotient (i : I) (p : R) : ∃ q, p - reduce i p = X i * q := by
  obtain ⟨f,h,rfl⟩ := presents p
  obtain ⟨hy,k⟩ := divide i h
  exact ⟨mk hy,(equal (a:=sub h (comp h (clip i))) (b:=mul (component i) hy)).mpr
    (k.mono fun _ ht => ht.symm)⟩

theorem cut (i : I) (p : R) (h : reduce i p = 0) : ∃ q, p = X i * q := by
  obtain ⟨q,e⟩ := quotient i p
  exact ⟨q,by rwa [h,sub_zero] at e⟩

theorem regularPair (i j : I) (e : j ≠ i) : Regular (X i,X j) R := by
  constructor
  · exact monic i
  intro x y h
  apply cut
  apply monic j
  have m := congrArg (reduce i) (show X j * x = X i * y from h)
  rwa [map_mul,map_mul,keep e,drop,zero_mul] at m

def rho (i j : I) := (reduce j).comp (reduce i)

theorem retract (i j : I) (p : R) : ideal (X i,X j) (p-rho i j p) := by
  obtain ⟨r,h⟩ := quotient i p
  obtain ⟨s,t⟩ := quotient j (reduce i p)
  refine ⟨r,s,?_⟩
  change p-reduce j (reduce i p) = X i*r+X j*s
  rw [←h,←t]
  abel

theorem ker (i j : I) (e : j ≠ i) (p : R) : ideal (X i,X j) p ↔ rho i j p = 0 := by
  constructor
  · rintro ⟨r,s,h⟩
    change p=X i*r+X j*s at h
    rw [h,rho,RingHom.comp_apply,map_add,map_mul,map_mul,drop,keep e,zero_mul,
      zero_add,map_mul,drop,zero_mul]
  intro h
  simpa only [h,sub_zero] using retract i j p

def f : R × R := (X 2,X 3)
def g : R × R := (X 0,X 1)

theorem second (x : R) :
    rho 0 1 (f.1 • x) = f.1 • rho 0 1 x ∧ rho 0 1 (f.2 • x) = f.2 • rho 0 1 x := by
  simp only [f,smul_eq_mul,rho,RingHom.comp_apply,map_mul,keep (show (2:I) ≠ 0 by decide),
    keep (show (2:I) ≠ 1 by decide),keep (show (3:I) ≠ 0 by decide),
    keep (show (3:I) ≠ 1 by decide),and_self]

theorem sequence : Sequence f g R := by
  have h : Regular f R := regularPair 2 3 (by decide)
  have k : ∀ p : R, ideal g p ↔ rho 0 1 p = 0 := ker 0 1 (by decide)
  refine ⟨regularPair 0 1 (by decide),?_,?_⟩
  · intro x e
    rw [k,(second x).1] at e
    exact (k x).mpr (h.first _ e)
  intro x y e
  rw [k,map_sub,(second x).2,(second y).1,sub_eq_zero] at e
  obtain ⟨z,hz⟩ := h.next _ _ e
  refine ⟨z,(k _).mpr ?_⟩
  rw [map_sub,sub_eq_zero]
  have idem : rho 0 1 (rho 0 1 x) = rho 0 1 x := by
    have a := (k _).mp (retract 0 1 x)
    rw [map_sub,sub_eq_zero] at a
    exact a.symm
  rw [←idem,hz]

theorem actual (x : Both R) (h : product f g x = 0) :
    ∃ z : Both R, ∃ t, x = product f g z + bottom (bottom t) :=
  fromCycle sequence x h

end
end KSGerm