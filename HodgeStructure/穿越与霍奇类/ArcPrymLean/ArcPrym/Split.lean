/-! Independent unit signs, parity, and balancing by quadratic letters. -/
namespace ArcPrym

theorem isolate (t r : Int) (h : t+r=0) (k : -t+r=0) : t=0 := by omega

theorem every_summand {I : Type} (s t : I → Int) (h : ∀ i, s i+t i=0)
    (k : ∀ i, -s i+t i=0) : ∀ i, s i=0 :=
  fun i => isolate _ _ (h i) (k i)

def missing : List Nat → Nat
  | [] => 0
  | n::ns => n%2 + missing ns

theorem parity (ns : List Nat) : ns.sum%2 = missing ns % 2 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.sum_cons,missing]
    omega

theorem pairing (ns : List Nat) (m : Nat) (h : (ns.sum+m)%2=0) :
    (∃ k, m+2*k=missing ns) ∨ (∃ k, missing ns+2*k=m) := by
  have he := parity ns
  by_cases hm : m ≤ missing ns
  · left
    exact ⟨(missing ns-m)/2,by omega⟩
  · right
    exact ⟨(m-missing ns)/2,by omega⟩

theorem balanced (mass n q : Nat) (h : mass=n*q) :
    ∃ k, n+n%2=2*k ∧ mass+(n%2)*q=2*k*q := by
  have e : n+n%2=2*((n+1)/2) := by omega
  exact ⟨(n+1)/2,e,by rw [←e,Nat.add_mul,h]⟩

theorem complete_split {I : Type} (s t : I → Int) (h : ∀ i, s i+t i=0)
    (k : ∀ i, -s i+t i=0) (ns : List Nat) (m : Nat) (h0 : (ns.sum+m)%2=0) :
    (∀ i, s i=0) ∧ ((∃ l, m+2*l=missing ns) ∨ (∃ l, missing ns+2*l=m)) :=
  ⟨every_summand s t h k,pairing ns m h0⟩
end ArcPrym
