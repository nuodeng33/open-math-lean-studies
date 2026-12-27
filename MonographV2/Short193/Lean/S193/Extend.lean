module
public import S193.Fold

/- Extend a packed scheme by a second block of monomial keys. The old and
new evaluations agree for vectors supported entirely in the first block. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Larger
set_option maxHeartbeats 1300000

def extend (s : Scheme) (keys : ℕ) : Scheme :=
  ⟨s.p,s.n,s.fuel,s.orig,s.dim+s.dim,keys,
   s.coeffMask + B^s.dim*s.coeffMask,s.quotientMask + B^s.dim*s.quotientMask⟩

theorem digit_restrict (x n i : ℕ) (hi : i < n) :
    digit (x%B^n) i = digit x i := by
  have h : B^i*B ∣ B^n := by
    rw [←pow_succ]
    exact pow_dvd_pow B hi
  rw [digit,digit,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ h]

theorem dot_extend {A : Type} [CommRing A] (n m : ℕ) (f g : ℕ → A)
    (z : ℕ) (h : ∀ i < n, g i = f i) (hz : z/B^n=0) :
    dot g z (n+m) = dot f z n := by
  induction n generalizing f g z with
  | zero =>
    rw [pow_zero,Nat.div_one] at hz
    subst z
    rw [dot_zero,dot_zero]
  | succ n ih =>
    rw [Nat.succ_add,dot,dot,h 0 (Nat.zero_lt_succ n)]
    have ht : z/B/B^n=0 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact hz
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)) (z/B)
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi)) ht]

variable {s : Scheme} {keys : ℕ}
theorem key_old (h : keys%B^s.dim=s.data) (i : ℕ) (hi : i<s.dim) :
    (extend s keys).key i = s.key i := by
  rw [key_digit,key_digit]
  change digit keys i = digit s.data i
  rw [←h,digit_restrict _ _ _ hi]

theorem good (h : keys%B^s.dim=s.data) (z : ℕ) (hz : z/B^s.dim=0) :
    Good (extend s keys) z ↔ Good s z := by
  have same {A : Type} [CommRing A] (x : ℕ → A) :
      dot ((extend s keys).basis x) z (extend s keys).dim = dot (s.basis x) z s.dim := by
    refine dot_extend s.dim s.dim _ _ _ ?_ hz
    intro i hi
    change evalMKey x s.n 0 ((extend s keys).key i) = evalMKey x s.n 0 (s.key i)
    rw [key_old h i hi]
  constructor
  · intro g
    refine ⟨g.1,?_⟩
    intro A _ hp x ho
    rw [←same x]
    exact g.2 hp x ho
  · intro g
    refine ⟨g.1,?_⟩
    intro A _ hp x ho
    rw [same x]
    exact g.2 hp x ho

theorem ready {mark : ℕ} (r : Ready s mark) (wide : ℕ)
    (h : keys%B^s.dim=s.data)
    (hm : wide+B^(s.dim+s.dim)=B*wide+1)
    (hc : keys &&& (keyMax*wide) = keys)
    (ht : checkData s.n (keys/B^s.dim) s.dim = true) :
    Ready (extend s keys) wide := by
  have hu := bound_repeated 1 (by decide) (s.dim+s.dim) wide (by simpa only [one_mul] using hm)
  have hb : Bound (keyMax * wide) keyMax := by
    simpa only [Nat.add_zero, Nat.mul_one] using
      bound_muladd keyMax hu (bound_zero 0) (by decide)
  refine ⟨hu,bound_mask hb hc,?_⟩
  intro i hi
  by_cases low : i<s.dim
  · rw [key_old h i low]
    exact r.cells i low
  · change i < s.dim+s.dim at hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    have hj : j<s.dim := by omega
    rw [key_digit]
    change mkeyExpsLe s.n 16 (digit keys (s.dim+j)) = true
    have hh := data_ok _ _ _ ht j hj
    rw [digit,Nat.div_div_eq_div_mul,←pow_add] at hh
    exact hh

#print axioms good
#print axioms ready
end MultiplicationBudget.BReflection.TransferWide.Packet.Larger
