import KSFinalSfTransfer

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {i j k : Key a} {S T : Word}

def point (i : Key a) (b : Bool) := node b i.1.val i.2.val

def fork (i : Key a) (b : Bool) :=
  atom (node b (i.1.val+1) i.2.val)+
    atom (node b (i.1.val+1) (i.2.val+2^i.1.val))

theorem point_live (i : Key a) (b : Bool) : live a (point i b) :=
  ⟨i.1.isLt.le,i.2.isLt⟩

theorem fork_size (i : Key a) (b : Bool) : (fork i b).card=2 := by simp [fork,atom]

theorem fork_live (i : Key a) (b : Bool) : ∀ x∈fork i b, live a x := by
  intro x hx
  have h := i.2.isLt
  simp only [fork,atom,Multiset.mem_add,Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact ⟨i.1.isLt,by rw [pow_succ];omega⟩

theorem join_live (h : ∀ x∈S, live a x) (g : ∀ x∈T, live a x) :
    ∀ x∈S+T,live a x := fun x hx => (Multiset.mem_add.mp hx).elim (h x) (g x)

theorem atom_live {x : Letter} (h : live a x) : ∀ y∈atom x,live a y := by
  intro y hy
  obtain rfl := Multiset.mem_singleton.mp hy
  exact h

theorem gate_eq (i : Key a) (b : Bool) :
    gate i b = fork i b + atom half + atom (point i (!b)) := rfl

theorem simple (i : Key a) (b : Bool) : Build a (gate i b) 1 := by
  refine .face ?_ ?_ (made_signs (.four b i.1.isLt _ i.2.isLt))
  · rw [gate_eq]
    exact join_live (join_live (fork_live i b) (atom_live trivial)) (atom_live (point_live i _))
  rw [gate_eq]
  simp [fork_size,atom]

theorem Up.sibling (h : Up i k) (b : Bool) :
    ∃ x : Letter, live a x ∧ fork i b = atom (point k b)+atom x := by
  have hk : k.2.val < 2^(i.1.val+1) := k.2.isLt.trans_eq (congrArg (fun e => (2:ℕ)^e) h.1)
  have he := (children k.2.val i.2.val i.1.val i.2.isLt).mpr h.2
  rw [Nat.mod_eq_of_lt hk] at he
  have hi := i.2.isLt
  have hp : point k b=node b (i.1.val+1) k.2.val := congrArg (fun e => node b e k.2.val) h.1
  rw [hp]
  rcases he with he|he
  · refine ⟨node b (i.1.val+1) (i.2.val+2^i.1.val),⟨i.1.isLt,by rw [pow_succ];omega⟩,?_⟩
    rw [he]
    rfl
  refine ⟨node b (i.1.val+1) i.2.val,⟨i.1.isLt,by rw [pow_succ];omega⟩,?_⟩
  rw [he]
  exact add_comm _ _

end Surface
end
end KSFinal
