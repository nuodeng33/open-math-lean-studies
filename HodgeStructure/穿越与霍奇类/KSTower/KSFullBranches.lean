import KSFullStrict
import KSFullGreen

namespace KSGrid
open NineTable Finset KSTower

/-- Source and destination after reversing the second diagram. -/
inductive Arrow : Node → Node → Prop
  | left (e : Edge) (j : V) : Arrow (src e,j) (dst e,j)
  | right (e : Edge) (i : V) : Arrow (i,dst e) (i,src e)

theorem raises {p q : Node} (a : Arrow p q) : height q = height p + 1 := by
  cases a with
  | left e j => simp only [height,grading]; omega
  | right e i =>
    simp only [height,grading]
    have h := levelsBound (dst e)
    rw [grading] at h
    omega

theorem step_nontrivial (e : Edge) : src e ≠ dst e := by
  intro h
  have k := grading e
  rw [h] at k
  omega

variable {R : Type*} [Ring R]

theorem originalArrows (X Y : Diagram R) (e : Edge) (i : V) :
    table X Y (dst e,i) (src e,i) = step e • X i (dst e) (src e) ∧
    table X Y (i,src e) (i,dst e) = step e • Y i (src e) (dst e) := by
  simp only [table,Matrix.add_apply,entryL,entryR,signedArrows,ite_true,
    ite_eq_right (step_nontrivial e),ite_eq_right (Ne.symm (step_nontrivial e)),add_zero,zero_add,and_self]

/-- Only the block identities needed to pass an adjacent cohomology
class to specified components. No strict degree inequality is assumed. -/
structure Pieces {D : Pair R} (C : Corners D Node) where
  E : (p : Node) → Component p → R
  small : ∀ p b, E p b ∈ D.zero
  closed : ∀ p b, D.d (E p b) = 0
  left : ∀ p b, E p b * C.p p = E p b
  right : ∀ p b, C.p p * E p b = E p b

namespace Pieces
variable {D : Pair R} {C : Corners D Node} (E : Pieces C)

def blockAt (p q : Node) (r : Labels) (M : R) :=
   E.E q (tag q r) * (M * E.E p (tag p r))

theorem passComponent (p q : Node) (r : Labels) (B : R) :
    E.blockAt p q r (C.p q * (B * C.p p)) = E.blockAt p q r B := by
  rw [blockAt,blockAt,← mul_assoc (E.E q _),←mul_assoc (E.E q _),E.left]
  rw [mul_assoc,mul_assoc,E.right]

theorem classChange (p q : Node) (r : Labels) (M u : R) (hu : u ∈ D.zero) :
    E.blockAt p q r (M + D.d u) = E.blockAt p q r M + D.d (E.blockAt p q r u) := by
  simp only [blockAt,add_mul,mul_add,D.dEven (E.small _ _),D.dEven hu,
     E.closed,zero_mul,mul_zero,add_zero,zero_add]

theorem nonzero (p q : Node) (r : Labels) (M B : R)
    (he : ∃ u, u ∈ D.zero ∧ C.p q * (B * C.p p) = M + D.d u)
    (hm : E.blockAt p q r M ∉ D.d.range) : E.blockAt p q r B ∉ D.d.range := by
  obtain ⟨u,hu,e⟩ := he
  rw [←E.passComponent,e,E.classChange _ _ _ _ u hu]
  intro h
  apply hm
  obtain ⟨v,hv⟩ := h
  exact ⟨v - E.blockAt p q r u,by rw [map_sub,hv,add_sub_cancel_right]⟩

def live (X Y : Diagram R) :=
    ∀ p q, Arrow p q → ∀ r, E.blockAt p q r (table X Y q p) ∉ D.d.range

def forced (B : R) :=
    ∀ p q, Arrow p q → ∀ r, E.blockAt p q r B ∉ D.d.range

def stableSelection (B : R) (S : Selection) :=
    ∀ p q, Arrow p q → ∀ r, E.blockAt p q r B ∉ D.d.range →
       S p (tag p r) = true → S q (tag q r) = true

theorem strict (B : R) (h : E.forced B) (S : Selection)
    (hs : proper S) (hh : E.stableSelection B S) : total tangentSum (numerator S) < 0 := by
  apply weightedStrict S hs
  exact ⟨fun j e r => hh _ _ (.left e j) r (h _ _ (.left e j) r),
     fun i e r => hh _ _ (.right e i) r (h _ _ (.right e i) r)⟩

end Pieces
end KSGrid
