module

public import RankCompetition.TR05.JetClusterBatch

/-!
Order the low rows first and rotate by their number. A high row with a
high successor sends a single pair to row zero and its other blocks to
one distinct row preceding the source.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeOdd

structure Rows (A q s : ℕ) where
  l : ℕ
  u : ℕ
  v : ℕ
  ha : 6 ≤ A
  hq : 3*A ≤ q
  sum : l+s = A
  low : 2 ≤ l
  short : l < s
  bound : s < 3*l
  mass : 2*u+3*v+1 = q
  save : s ≤ 3*v+2
  fit : u+4*v+s ≤ q+1

variable {A q s : ℕ}

theorem split (ha : 6 ≤ A) (hq : 3*A ≤ q) (hs : A < 2*s) (hsl : 4*s < 3*A) :
    Nonempty (Rows A q s) := by
  obtain ⟨u,v,hm,hu,hv⟩ : ∃ u v, 2*u+3*v+1=q ∧ s ≤ 3*v+2 ∧ 3*v ≤ s+3 := by
    by_cases h : (q-1-3*(s/3))%2=0
    · exact ⟨(q-1-3*(s/3))/2,s/3,by omega,by omega,by omega⟩
    · exact ⟨(q-1-3*(s/3+1))/2,s/3+1,by omega,by omega,by omega⟩
  exact ⟨⟨A-s,u,v,ha,hq,by omega,by omega,by omega,by omega,hm,hu,by omega⟩⟩

namespace Rows

variable (c : Rows A q s)

def forward (i : Fin A) : Fin A :=
  ⟨if i.val < s then i.val+c.l else i.val-s,by
    have := c.sum
    have := c.low
    split <;> omega⟩

def reverse (i : Fin A) : Fin A :=
  ⟨if i.val < c.l then i.val+s else i.val-c.l,by
    have := c.sum
    have := c.low
    split <;> omega⟩

def rotate : Equiv.Perm (Fin A) where
  toFun := c.forward
  invFun := c.reverse
  left_inv := by
    intro i
    apply Fin.ext
    have := c.sum
    simp only [forward,reverse]
    split_ifs <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    have := c.sum
    simp only [forward,reverse]
    split_ifs <;> omega

theorem turn (i : Fin A) : c.rotate i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have := c.low
  have := c.short
  change (if i.val<s then i.val+c.l else i.val-s) = _ at he
  split at he <;> omega

def sends (i : Fin A) := c.l ≤ i.val ∧ i.val < s
def receives (i : Fin A) := 0 < i.val ∧ i.val ≤ s-c.l

def shared : Fin A := ⟨0,by have := c.ha; omega⟩

def target (i : Fin A) : Fin A :=
  ⟨i.val+1-c.l,by have := c.low; omega⟩

def size (i : Fin A) := if i.val < c.l then q else q+1

def charge (i : Fin A) := if c.sends i then 2*(q+1)+3*c.v else c.size i

def width (i : Fin A) :=
  (if c.receives i then q-1 else 0) + (if i=c.shared then 2*(s-c.l) else 0)

def cost (i : Fin A) :=
  (if c.receives i then c.u+4*c.v else 0) + (if i=c.shared then s-c.l else 0)

end Rows
end RankCompetition.TR05.Jet.Cluster.EdgeOdd
