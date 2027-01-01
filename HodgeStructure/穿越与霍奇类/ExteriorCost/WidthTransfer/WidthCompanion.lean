import WidthKeep

/-! Eliminate the companion rows while retaining a nilpotent common factor. -/
namespace WidthTransfer

variable {R : Type*} [CommRing R]

def lengthAt (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => lengthAt r i + r i

def total (x : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => total x i + x i

def follow (θ : R) (r : ℕ → ℕ) (x : R) (z : ℕ → R) : ℕ → R
  | 0 => x
  | i+1 => θ^(r i) * follow θ r x z i - z i

def firstRows (θ : R) (r : ℕ → ℕ) (v : ℕ → R) (i : ℕ) :=
  θ^(r i)*v i - v (i+1)

def lastRow (θ : R) (r : ℕ → ℕ) (q v : ℕ → R) (k : ℕ) :=
  θ^(r k)*v k - total (fun i => q i*v i) (k+1)

def poly (θ : R) (r : ℕ → ℕ) (q : ℕ → R) (k : ℕ) :=
  total (fun i => q i*θ^(lengthAt r i)) k

theorem decode (θ : R) (r : ℕ → ℕ) (v : ℕ → R) :
    follow θ r (v 0) (firstRows θ r v) = v := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [follow, ih, firstRows]
    ring

theorem encode (θ : R) (r : ℕ → ℕ) (x : R) (z : ℕ → R) :
    firstRows θ r (follow θ r x z) = z ∧ follow θ r x z 0 = x := by
  refine ⟨?_,rfl⟩
  funext i
  rw [firstRows, follow]
  ring

theorem recenter (θ h : R) (r : ℕ → ℕ) (v : ℕ → R) (i : ℕ) :
    h*v i = h*θ^(lengthAt r i)*v 0 +
      follow θ r 0 (fun j => h*firstRows θ r v j) i := by
  induction i with
  | zero => simp [lengthAt,follow]
  | succ i ih =>
    rw [lengthAt, pow_add, follow, firstRows]
    rw [show follow θ r 0 (fun j => h*firstRows θ r v j) i =
      h*v i - h*θ^(lengthAt r i)*v 0 from eq_sub_of_add_eq' ih.symm]
    ring

theorem carry (θ h : R) (r : ℕ → ℕ) (q v : ℕ → R) (k : ℕ) :
    h*total (fun i => q i*v i) k =
      h*poly θ r q k * v 0 +
      total (fun i => q i*follow θ r 0 (fun j => h*firstRows θ r v j) i) k := by
  induction k with
  | zero => simp [total,poly]
  | succ k ih =>
    have hx := recenter θ h r v k
    rw [total, mul_add h, ih]
    unfold poly
    simp only [total]
    rw [show h*(q k*v k)=q k*(h*v k) by ring,hx]
    ring

theorem companion (θ h : R) (r : ℕ → ℕ) (q v : ℕ → R) (k : ℕ) :
    h*lastRow θ r q v k -
       lastRow θ r q (follow θ r 0 (fun j => h*firstRows θ r v j)) k =
       h*(θ^(lengthAt r (k+1))-poly θ r q (k+1))*v 0 := by
  unfold lastRow
  rw [lengthAt, pow_add, mul_sub, carry, show h*(θ^(r k)*v k)=θ^(r k)*(h*v k) by ring,
      recenter]
  ring

end WidthTransfer
