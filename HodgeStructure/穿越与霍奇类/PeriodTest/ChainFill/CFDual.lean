import CFBody

namespace ChainFill

variable {R : Type} [AddCommGroup R]

theorem W_add (x y : Body R) : W (x+y) = W x + W y := by
  apply Prod.ext
  · funext i
    ext <;> simp [W, A]
  · ext <;> simp [W, A, v, last] <;> abel

def dual {B : Type} [AddCommGroup B] (f g : B → B) (x : B × B) : B × B :=
  (f x.1, f x.2 + g x.1)

theorem triangular {B : Type} [AddCommGroup B] (f g : B → B) (x : B × B)
    (h : ∀ y, g (f y) = 0) (i : ℕ) :
    (dual f g)^[i+1] x = (f^[i+1] x.1, f^[i] (f x.2 + g x.1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply' f (i+1), Function.iterate_succ_apply' f i,
      Function.iterate_succ_apply' f i]
    simp only [dual, h, add_zero]

theorem first_entry {B : Type} [AddCommGroup B] (f g : B → B) (x : B × B) (i : ℕ) :
    ((dual f g)^[i] x).1 = f^[i] x.1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
    exact congrArg f ih

theorem second_entry {B : Type} [AddCommGroup B] (f g : B → B) (x : B)
    (hf : f 0 = 0) (hg : g 0 = 0) (i : ℕ) :
    (dual f g)^[i] (0,x) = (0, f^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' f]
    simp [dual, hf, hg]

theorem deformed_W (x : Body R × Body R) : (dual W H)^[14] x = (0,0) := by
  rw [show 14 = 7+7 by rfl, Function.iterate_add_apply]
  have h0 : ((dual W H)^[7] x).1 = 0 := by rw [first_entry, W_zero]
  generalize (dual W H)^[7] x = z at *
  obtain ⟨v, y⟩ := z
  change v = 0 at h0
  subst v
  have hw : W (0 : Body R) = 0 := by
    have aux := W_add (0 : Body R) 0
    simpa only [add_zero, left_eq_add] using aux
  have hh : H (0 : Body R) = 0 := by
    ext <;> simp [H, h]
  rw [second_entry W H y hw hh, W_zero]

theorem deformed_n (k : ℕ) (hk : 0 < k) (x : Body R × Body R) :
    (dual (n k) D)^[k+1] x = (0,0) := by
  rw [triangular _ _ _ (Dn k), Function.iterate_succ_apply (n k),
    n_zero k hk, n_zero k hk]

theorem commute (k : ℕ) (hk : 2 ≤ k) (x : Body R × Body R) :
    dual (n k) D (dual W H x) = dual W H (dual (n k) D x) := by
  apply Prod.ext
  · exact nW k x.1
  · change n k (W x.2 + H x.1) + D (W x.1) =
      W (n k x.2 + D x.1) + H (n k x.1)
    rw [n_add, W_add, add_assoc, add_assoc, nW, rel k hk]

theorem stencil (k : ℕ) (hk : 2 ≤ k) (x : Body R × Body R) (a : R) :
    dual (n k) D (dual W H x) = dual W H (dual (n k) D x) ∧
    (dual (n k) D)^[k+1] x = (0,0) ∧ (dual W H)^[14] x = (0,0) ∧
    tracePair a = -a :=
  ⟨commute k hk x, deformed_n k (by omega) x, deformed_W x, trace a⟩

end ChainFill
