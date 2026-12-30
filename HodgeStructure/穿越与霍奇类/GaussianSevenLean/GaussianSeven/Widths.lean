/-!
Cartan-product size from the two extreme circle weights.
Geometers supply the assertion that both extreme weights occur. This part
works for any collecting list of factors and any residual integer character.
-/
namespace GaussianSeven

def width (a : Nat) (e : Int) : Int :=
  if e < 0 then (a:Int)-e else (a:Int)+e

theorem extremes (a : Nat) (e : Int) :
    e+(a:Int) ≤ width a e ∧ -(e-(a:Int)) ≤ width a e ∧
     (e+(a:Int)=width a e ∨ -(e-(a:Int))=width a e) := by
  unfold width
  split <;> omega

theorem level_bound (a : Nat) (e u l : Int)
    (hu : e+(a:Int) ≤ l) (hd : -l ≤ e-(a:Int))
    (hw : e-(a:Int) ≤ u ∧ u ≤ e+(a:Int)) :
    width a e ≤ l ∧ -width a e ≤ u ∧ u ≤ width a e := by
  obtain ⟨p,q,r⟩ := extremes a e
  omega

theorem support_cost (a : Nat) (e : Int) (d p : Nat)
    (hu : e+(a:Int) ≤ (d:Int)-2*(p:Int))
    (hd : 2*(p:Int)-(d:Int) ≤ e-(a:Int))
    (hk : ∃ u : Int, e+(a:Int)=(d:Int)-2*u) :
    ∃ t : Nat, p≤t ∧ (d:Int)=width a e + 2*(t:Int) := by
  obtain ⟨u,h⟩ := hk
  have h0 := (level_bound a e (e+a) ((d:Int)-2*p)
    (by omega) (by omega) ⟨by omega,by omega⟩).1
  by_cases he : e < 0
  · refine ⟨(u+e).toNat,by omega,?_⟩
    unfold width
    split <;> omega
  · refine ⟨u.toNat,by omega,?_⟩
    unfold width
    split <;> omega

theorem signed_slot (r j : Nat) (h : 0<j) (hb : j < 2*r+1) :
    min j (2*r+1-j) ≤ r ∧ 0 < min j (2*r+1-j) := by omega

theorem center_order (m r n : Nat) (hn : n=2*r+1)
    (hr : n ∣ m*r) : n ∣ m := by
  obtain ⟨k,h⟩ := hr
  have h1 : (m:Int)=(n:Int)*((m:Int)-2*(k:Int)) := by
    have e : (m:Int)*(r:Int)=(n:Int)*(k:Int) := by
      simpa using congrArg (fun x : Nat => (x:Int)) h
    have e' : (n:Int)=2*(r:Int)+1 := by omega
    grind
  have p : (m:Int) - 2*(k:Int) ≥ 0 := by
    by_cases hx : (m:Int) - 2*(k:Int) ≥ 0
    · exact hx
    · have hm := Int.mul_neg_of_pos_of_neg (show (0:Int)<n by omega)
          (show (m:Int)-2*(k:Int)<0 by omega)
      omega
  refine ⟨m-2*k, ?_⟩
  have e'' : (↑(m-2*k):Int)=(m:Int)-2*(k:Int) := by omega
  have h2 : (↑(n*(m-2*k)):Int)=(m:Int) := by
    rw [Int.natCast_mul,e'']
    exact h1.symm
  omega

end GaussianSeven
