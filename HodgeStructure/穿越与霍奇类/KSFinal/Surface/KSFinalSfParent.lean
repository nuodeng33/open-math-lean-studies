import KSFinalCcCeiling

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

abbrev Value (a : ℕ) := Key a → ℤ

def signal (a : ℕ) (S : Word) : Value a := fun k => flux k S

def Up (i k : Key a) :=
  k.1.val=i.1.val+1 ∧ k.2.val%2^i.1.val=i.2.val

theorem Up.ne {i k : Key a} (h : Up i k) : i≠k := by
  rintro rfl
  have := h.1
  omega

theorem Up.strict {i k : Key a} (h : Up i k) : i.1.val<k.1.val := by
  have := h.1
  omega

theorem Up.asym {i k : Key a} (h : Up i k) : ¬ Up k i :=
  fun e => (not_lt.mpr h.strict.le) e.strict

theorem same_key {i k : Key a} (he : i.1.val=k.1.val) (hj : i.2.val=k.2.val) : i=k := by
  obtain ⟨⟨r,hr⟩,⟨z,hz⟩⟩ := i
  obtain ⟨⟨e,he'⟩,⟨j,hj'⟩⟩ := k
  change r=e at he
  change z=j at hj
  subst r;subst z;rfl

theorem Up.unique {i j k : Key a} (h : Up i k) (e : Up j k) : i=j := by
  have hi := h.1
  have hj := e.1
  have hh : i.1.val=j.1.val := by omega
  exact same_key hh (by rw [← h.2,← e.2,hh])

def incoming (S : Word) (k : Key a) := prior S k.1.val k.2.val
def gain (S : Word) (k : Key a) := birth S k.1.val k.2.val

theorem Up.input {i k : Key a} (h : Up i k) (S : Word) : incoming S k=flux i S := by
  change prior S k.1.val k.2.val=_
  refine (congrArg (fun e : ℕ => prior S e k.2.val) h.1).trans ?_
  rw [prior,h.2,flux_eq]

theorem parent {S : Word} {k : Key a} (h : incoming S k ≠ 0) :
    ∃ i : Key a, Up i k ∧ flux i S≠0 := by
  have hp : 0<k.1.val := by
    by_contra! he
    apply h
    exact congrArg (fun r : ℕ => prior S r k.2.val) (Nat.eq_zero_of_le_zero he)
  let e := k.1.val-1
  let i : Key a := ⟨⟨e,by unfold e;omega⟩,
    ⟨k.2.val%2^e,Nat.mod_lt _ (by positivity)⟩⟩
  have hi : Up i k := ⟨show k.1.val=k.1.val-1+1 by omega,rfl⟩
  exact ⟨i,hi,fun hz => h ((hi.input S).trans hz)⟩

end Surface
end
end KSFinal
