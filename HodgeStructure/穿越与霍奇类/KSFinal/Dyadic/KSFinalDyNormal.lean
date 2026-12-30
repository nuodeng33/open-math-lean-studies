import KSFinalDyAssembly

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

def atTop (a : ℕ) : Letter → Prop
  | half => True
  | node _ e _ => e=a

def Flat (a : ℕ) (S : Word) := ∀ x∈S, atTop a x

def Normalize (a : ℕ) (S : Word) :=
  ∃ T : Word, Flat a T ∧ val a T=val a S ∧ ∀ U, Makes a (U+T) → Makes a (U+S)

variable {a : ℕ} {S T : Word}

theorem Normalize.refl (h : Flat a S) : Normalize a S := ⟨S,h,rfl,fun _ he => he⟩

theorem Normalize.atom {x : Letter} (hx : atTop a x) : Normalize a (atom x) := by
  apply Normalize.refl
  intro y hy
  rw [Fermat.atom,Multiset.mem_singleton] at hy
  rwa [hy]

theorem Normalize.add (hs : Normalize a S) (ht : Normalize a T) : Normalize a (S+T) := by
  obtain ⟨S',hs',es,rs⟩ := hs
  obtain ⟨T',ht',et,rt⟩ := ht
  refine ⟨S'+T',?_,by rw [val_add,val_add,es,et],?_⟩
  · intro x hx
    exact (Multiset.mem_add.mp hx).elim (hs' x) (ht' x)
  intro U hu
  rw [← add_assoc] at hu ⊢
  have h := rt _ hu
  rw [add_right_comm] at h ⊢
  exact rs _ h

theorem normalize_node (b : Bool) (e j : ℕ) (he : e≤a) (hj : j<2^e) :
    Normalize a (atom (node b e j)) := by
  have aux (n : ℕ) : ∀ i, i≤a → a-i≤n → ∀ r, r<2^i →
      Normalize a (atom (node b i r)) := by
    induction n with
    | zero =>
      intro i hi h r _
      exact Normalize.atom (show i=a by omega)
    | succ n ih =>
      intro i hi h r hr
      by_cases hh : i=a
      · exact Normalize.atom hh
      have h1 := ih (i+1) (by omega) (by omega) r (by rw [pow_succ];omega)
      have h2 := ih (i+1) (by omega) (by omega) (r+2^i) (by rw [pow_succ];omega)
      have h3 : Normalize a (split b i r) :=
        (h1.add h2).add (Normalize.atom (show atTop a half from trivial))
      obtain ⟨T,hT,hv,hm⟩ := h3
      refine ⟨T,hT,?_,fun U hu => pull (by omega) b r hr U (hm U hu)⟩
      rw [hv,val_split b (by omega) r,val_atom]
  exact aux _ e he le_rfl j hj

theorem normalize {S : Word} (h : ∀ x∈S, live a x) : Normalize a S := by
  induction S using Multiset.induction_on with
  | empty => exact Normalize.refl (by simp [Flat])
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := (Multiset.forall_mem_cons.mp h)
    rw [← Multiset.singleton_add]
    apply Normalize.add _ (ih hs)
    cases x with
    | half => exact Normalize.atom trivial
    | node b e j => exact normalize_node b e j hx.1 hx.2

end Fermat

end Dyadic
end
end KSFinal
