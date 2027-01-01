import SixRead

namespace SixStep
variable {V R : Type*} [AddCommGroup V] [AddCommGroup R]
variable {A T W : V →+ V} {i last : ℕ} {x y : V}

theorem cutoff (r : Read A R last) {b k j : ℕ} (h : walk A b y=0)
    (hj : j≤last) (hk : k≤j) (hv : j-k+b≤last) :
    r.row j (walk A k y) = 0 := by
  have cut := advance r (j-k) b hv y
  rw [h,map_zero] at cut
  have u := advance r (j-k) k (by omega) y
  rw [Nat.sub_add_cancel hk] at u
  exact u.trans cut.symm

def joint (T : V →+ V) (r : Read A R (4*i)) (s : Read A R (2*i-1))
    (x y : V) (a b : ℕ) : Prop :=
  let v := T (walk A a x + walk A b y)
  r.row (i-1+a) v = s.row (i-1+b) v

theorem compare (r : Read A R (4*i)) (s : Read A R (2*i-1))
    (hw : ∀ v,W (A v) = A (W v))
    (ht : ∀ v,T (A v) = A (T v)+A (W v))
    (hy : walk A (2*i) y=0)
    {a b : ℕ} (ha : i-1+a ≤ 4*i) (hb : i-1+b ≤ 2*i-1)
    (hu : i-1+b < a) (hv : i-1+a-b+2*i ≤ 4*i)
    (h : joint T r s x y a b) :
    r.row (i-1) (T x)+a • r.row (i-1) (W x) =
    s.row (i-1) (T y)+b • s.row (i-1) (W y) := by
  obtain ⟨w,t⟩ := preserves hw ht hy
  unfold joint at h
  dsimp only at h
  simp only [map_add,commute_shift hw ht,map_nsmul,
    advance r _ _ ha,advance s _ _ hb,
    above s _ _ hu hb,cutoff r t ha (show b≤i-1+a by omega) hv,
    cutoff r w ha (show b≤i-1+a by omega) hv] at h
  simpa using h

end SixStep
