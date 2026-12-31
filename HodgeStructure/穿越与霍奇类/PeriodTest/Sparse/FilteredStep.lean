import HiggsExact
import Mathlib.Algebra.Group.Hom.Basic

/-! The leading symbol incorporates the nonzero pole scalar. -/
namespace SparseHiggs
variable {ι κ ρ C E A B : Type*} [Fintype ι] [AddCommGroup C]
  [AddCommGroup E] [AddCommGroup A] [AddCommGroup B]
  {a q n m : ℕ} {c : κ → ℕ} {R : Rows ι κ ρ C c (q*a)}

structure Filtration (X : Type*) [AddCommGroup X] (m : ℕ) where
  mem : ℕ → X → Prop
  down : ∀ i j x, i ≤ j → mem j x → mem i x
  sub : ∀ i x y, mem i x → mem i y → mem i (x-y)
  endZero : ∀ x, mem (m+2) x → x = 0

structure Model (R : Rows ι κ ρ C c (q*a)) (n m : ℕ)
    (E A B : Type*) [AddCommGroup E] [AddCommGroup A] [AddCommGroup B] where
  first : 1 ≤ n
  order : n ≤ m
  count : Fintype.card ι < (n-1)*q
  shift : ∀ k, c k < a
  relShift : ∀ r, R.s r < a
  F : Filtration E m
  G : Filtration A m
  β : E →+ B
  D : E →+ A
  symbol : ℕ → E → Values ι κ C
  read : ℕ → A →+ ((ι → ℕ) → Values ι κ C)
  realize : ∀ p g, n ≤ p → p ≤ m+1 → Valid c ((p+1)*q*a) g → Sat R (p*q*a) g →
    ∃ x, F.mem p x ∧ β x = 0 ∧ symbol p x = g
  lead : ∀ p x, n ≤ p → p ≤ m+1 → F.mem p x → β x = 0 →
    G.mem p (D x) ∧ Follows a q p c (read p (D x)) (symbol p x)
  detect : ∀ p x, n ≤ p → p ≤ m+1 → F.mem p x → β x = 0 →
    (∀ k v, wt v + c k = (p+1)*q*a → symbol p x k v = 0) → F.mem (p+1) x
  row : ∀ p x, n ≤ p → p ≤ m+1 → G.mem p (D x) →
    ∀ u, wt u = q → Sat R ((p-1)*q*a) (read p (D x) u)
  curl : ∀ p x, n ≤ p → p ≤ m+1 → G.mem p (D x) →
    ∀ k, Exchange a (c k) q p (fun u ↦ read p (D x) u k)
  detectD : ∀ p y, n ≤ p → p ≤ m+1 → G.mem p y →
    (∀ u k v, wt u = q → wt v + c k = p*q*a → read p y u k v = 0) → G.mem (p+1) y

namespace Model
variable [DecidableEq ι] (H : Model R n m E A B)

theorem improve {p : ℕ} {x : E} (hp : n ≤ p) (ht : p ≤ m+1)
    (hF : H.F.mem n x) (hG : H.G.mem p (H.D x)) :
    ∃ y, H.F.mem n y ∧ H.β y = H.β x ∧ H.G.mem (p+1) (H.D y) := by
  obtain ⟨g,⟨hg,hr,hm⟩,_⟩ := exactRows H.relShift H.shift H.count H.first hp
    (H.row p x hp ht hG) (H.curl p x hp ht hG)
  obtain ⟨z,hz,hzβ,hs⟩ := H.realize p g hp ht hg hr
  obtain ⟨hzD,hl⟩ := H.lead p z hp ht hz hzβ
  refine ⟨x-z,H.F.sub n x z hF (H.F.down n p z hp hz),?_,?_⟩
  · rw [map_sub,hzβ,sub_zero]
  rw [map_sub]
  refine H.detectD p _ hp ht (H.G.sub p _ _ hG hzD) ?_
  intro u k v hu hv
  rw [map_sub]
  change H.read p (H.D x) u k v - H.read p (H.D z) u k v = 0
  rw [← hm u k v hu hv,← hl u k v hu hv,hs,sub_self]

theorem inject {p : ℕ} {x : E} (hp : n ≤ p) (ht : p ≤ m+1)
    (hF : H.F.mem p x) (hb : H.β x = 0) (hd : H.D x = 0) :
    H.F.mem (p+1) x := by
  have hl := (H.lead p x hp ht hF hb).2
  apply H.detect p x hp ht hF hb
  intro k v hv
  obtain ⟨u,w,hu,hw,he⟩ := divide H.count H.first (show n ≤ p+1 by omega) (H.shift k) v hv
  have hw' : wt w + c k = p*q*a := by simpa using hw
  rw [funext he,hl u k w hu hw',hd,map_zero]
  rfl

end Model
end SparseHiggs
