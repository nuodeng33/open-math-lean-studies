import BlockTraceSignal

noncomputable section
namespace BlockTrace

variable {R K : Type*} [CommRing R] [Field K] {b : ℕ}

def endRow (f : K →+* R) (q : ℕ → K) (b : ℕ) (Y Z : R) (v : ℕ → R) :=
    (Y^2-Z)*v (b-1) - (Y*Z)*(∑ j ∈ Finset.range b, f (q j)*v j)

def wire (Y Z : R) (v : ℕ → R) (i : ℕ) :=
  (Y^2-Z)*v i - Z*v (i+1)

theorem orbit (t u : R) (v : ℕ → R) (hv : ∀ i, i+1<b → v (i+1)=t*v i)
    (h0 : v 0=u) (i : ℕ) (hi : i<b) : v i = t^i*u := by
  induction i with
  | zero => rwa [pow_zero,one_mul]
  | succ i ih => rw [hv _ hi,ih (by omega),pow_succ',mul_assoc]

theorem zero_wires (w S : R) (v : ℕ → R)
    (hv : ∀ i, i+1<b → v (i+1)=phase (w*S)*v i)
    (i : ℕ) (hi : i+1<b) :
    wire (power 2 b w S) (w^(2*b)) v i=0 := by
  rw [wire,phase_eq,hv i hi,mul_assoc,sub_self]

theorem end_read (f : K →+* R) (q : ℕ → K) (hb : 2 ≤ b) (w S : R) (v : ℕ → R)
    (hv : ∀ i, i+1<b → v (i+1)=phase (w*S)*v i)
    (h0 : v 0=1) :
    endRow f q b (power 2 b w S) (w^(2*b)) v = readout f q b w S := by
  let r := phase (w*S)
  have e : ∀ i, i<b → v i = r^i :=
    fun i hi => (orbit r 1 v hv h0 i hi).trans (mul_one _)
  have h : ∑ j ∈ Finset.range b, f (q j) * v j = testpol f q b r :=
    Finset.sum_congr rfl (fun j hj => by rw [e j (Finset.mem_range.mp hj)])
  rw [endRow,h,phase_eq,e _ (by omega),readout,tail]
  change w^(2*b)*r*r^(b-1)- _ = w^(2*b)*(r^b- _)
  rw [show r^b=r*r^(b-1) from (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])]
  ring

end BlockTrace
