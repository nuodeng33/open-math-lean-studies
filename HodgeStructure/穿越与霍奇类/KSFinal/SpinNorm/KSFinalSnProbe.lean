import KSFinalSnVisible
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Prod

namespace KSFinal
namespace SpinNorm

variable {K I J L U : Type*} [Field K] [AddCommGroup U] [Module K U]

theorem span_detects (b : I → U) (hb : Submodule.span K (Set.range b) = ⊤)
    (f : U → K)
    (add : ∀ x y, f (x + y) = f x + f y)
    (scalar : ∀ (a : K) x, f (a • x) = a * f x)
    (x : U) (hx : f x ≠ 0) : ∃ i, f (b i) ≠ 0 := by
  by_contra! no
  have he : x ∈ Submodule.span K (Set.range b) := by rw [hb]; exact Submodule.mem_top
  apply hx
  exact Submodule.span_induction (p := fun v _ => f v = 0)
    (by rintro v ⟨i, rfl⟩; exact no i)
    (by simpa using scalar 0 0)
    (fun v w _ _ hv hw => by rw [add,hv,hw,add_zero])
    (fun a v _ hv => by rw [scalar,hv,mul_zero]) he

abbrev Pair (K : Type*) := K × K
abbrev Double (K : Type*) := Pair K × Pair K

def pairDot (x y : Pair K) : K := x.1*y.1 + x.2*y.2

/-- The two possible matchings on the multiplicity spaces.
The two slots of the first variable belong to one simple factor. -/
def measure (a b : K) (x : Double K) (u v : Pair K) : K :=
  a * pairDot x.1 u * pairDot x.2 v + b * pairDot x.1 v * pairDot x.2 u

def mixed (a b : K) (x y : Double K) (u v : Pair K) : K :=
  measure a b (x+y) u v - measure a b x u v - measure a b y u v

theorem mixed_add (a b : K) (x y z : Double K) (u v : Pair K) :
    mixed a b (x+y) z u v = mixed a b x z u v + mixed a b y z u v := by
  simp [mixed, measure, pairDot]
  ring

theorem mixed_scale (a b c : K) (x y : Double K) (u v : Pair K) :
    mixed a b (c • x) y u v = c * mixed a b x y u v := by
  simp [mixed, measure, pairDot]
  ring

theorem mixed_symm (a b : K) (x y : Double K) (u v : Pair K) :
    mixed a b x y u v = mixed a b y x u v := by
  unfold mixed
  rw [add_comm x y]
  ring

theorem mixed_self (a b : K) (x : Double K) (u v : Pair K) :
    mixed a b x x u v = 2 * measure a b x u v := by
  simp [mixed, measure, pairDot]
  ring

theorem probe_two [CharZero K] (a b : K) (u v : Pair K)
    (E : I → Double K) (he : Submodule.span K (Set.range E) = ⊤)
    (x : Double K) (h : measure a b x u v ≠ 0) :
    (∃ i, measure a b (E i) u v ≠ 0) ∨
    (∃ i j, i ≠ j ∧ measure a b (E i + E j) u v ≠ 0) := by
  have hh : mixed a b x x u v ≠ 0 := by
    rw [mixed_self]
    exact mul_ne_zero (by norm_num) h
  obtain ⟨i,p⟩ := span_detects E he (fun t => mixed a b t x u v)
    (fun r s => mixed_add a b r s x u v) (fun c t => mixed_scale a b c t x u v) x hh
  rw [mixed_symm] at p
  obtain ⟨j,q⟩ := span_detects E he (fun t => mixed a b t (E i) u v)
    (fun r s => mixed_add a b r s (E i) u v)
    (fun c t => mixed_scale a b c t (E i) u v) x p
  by_cases any : ∃ k, measure a b (E k) u v ≠ 0
  · exact .inl any
  push Not at any
  by_cases r : j = i
  · subst j
    rw [mixed_self, any i, mul_zero] at q
    contradiction
  right
  refine ⟨j,i,r,?_⟩
  simpa [mixed, any i, any j] using q

end SpinNorm
end KSFinal
