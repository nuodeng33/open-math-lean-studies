import PairKernel
import Mathlib.Algebra.BigOperators.Pi

/-! A second local class with the same coordinate forces the first
class to have a nontrivial component in the old representation. -/
namespace PairMirror
open PairKernel Finset
variable {K E I G : Type*} [Field K] [AddCommGroup E] [Module K E]

structure Data (o : Old K E I G) where
  a : I → E
  b : I → E
  weight : I → K
  unit : ∀ i, weight i ≠ 0
  here : ∀ i, o.p (a i) i = 1
  away : ∀ i j, i ≠ j → o.p (a i) j = 0
  same : ∀ i, o.p (a i) = o.p (b i)
  diag : ∀ i, o.form (a i) (a i) ≠ 0
  disjoint : ∀ i, o.form (a i) (b i) = 0

variable {o : Old K E I G} (p : Data o)

def act (i : I) (x : E) : E :=
  x + (p.weight i * o.form x (p.a i)) • p.a i

def closed (B : Submodule K E) : Prop := ∀ i, ∀ x ∈ B, act p i x ∈ B

theorem pairDiff (i : I) : p.a i - p.b i ∈ LinearMap.ker o.p := by
  rw [LinearMap.mem_ker,map_sub,p.same,sub_self]

theorem meets (i : I) : o.form (p.a i - p.b i) (p.a i) ≠ 0 := by
  rw [o.symm,map_sub,p.disjoint,sub_zero]
  exact p.diag i

theorem mobile (i : I) : ∃ g, o.T g (p.a i) ≠ p.a i := by
  by_contra! h
  have hh := annihilates o (p.a i) h (pairDiff p i)
  exact meets p i ((o.symm _ _).trans hh)

theorem extract {B : Submodule K E} (cl : closed p B) (i : I)
    {x : E} (hx : x ∈ B) (h : o.form x (p.a i) ≠ 0) : p.a i ∈ B := by
  have hh := B.sub_mem (cl i x hx) hx
  rw [act,add_sub_cancel_left] at hh
  have he := mul_ne_zero (p.unit i) h
  have hz := B.smul_mem (p.weight i * o.form x (p.a i))⁻¹ hh
  rwa [inv_smul_smul₀ he] at hz

theorem readAll {B : Submodule K E} (cl : closed p B)
    (hb : LinearMap.ker o.p ≤ B) (i : I) : p.a i ∈ B :=
  extract p cl i (hb (pairDiff p i)) (meets p i)

variable [Fintype I]

def lift (z : I → K) : E := ∑ i, z i • p.a i

theorem recover (z : I → K) : o.p (lift p z) = z := by
  classical
  funext i
  simp only [lift,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single i]
  · rw [p.here,mul_one]
  · intro j _ hji
    rw [p.away j i hji,mul_zero]
  · simp

theorem residual (x : E) : x - lift p (o.p x) ∈ LinearMap.ker o.p := by
  rw [LinearMap.mem_ker,map_sub,recover,sub_self]

theorem total {B : Submodule K E} (cl : closed p B)
    (hb : LinearMap.ker o.p ≤ B) : B = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have h : lift p (o.p x) ∈ B := B.sum_mem fun i _ => B.smul_mem _ (readAll p cl hb i)
  simpa using B.add_mem (hb (residual p x)) h

theorem detect (x : E) (fixed : ∀ g, o.T g x = x) (hn : x ≠ 0) :
    ∃ i, o.form x (p.a i) ≠ 0 := by
  by_contra! h
  apply hn
  apply o.nd
  intro y
  have hh := annihilates o x fixed (residual p y)
  rw [map_sub] at hh
  have he : o.form x (lift p (o.p y)) = 0 := by
    simp [lift,map_sum,map_smul,h]
  rwa [he,sub_zero] at hh

theorem irreducible (B : Submodule K E) (st : Stable o.T B) (cl : closed p B) :
    B = ⊥ ∨ B = ⊤ := by
  by_cases h : B = ⊥
  · exact Or.inl h
  right
  apply total p cl
  have ex : ∃ x ∈ B, x ≠ 0 := by
    by_contra! he
    apply h
    apply le_bot_iff.mp
    intro x hx
    exact (Submodule.mem_bot K).mpr (he _ hx)
  obtain ⟨x,hx,hn⟩ := ex
  by_cases hfix : ∀ g, o.T g x = x
  · obtain ⟨i,hi⟩ := detect p x hfix hn
    obtain ⟨g,hg⟩ := mobile p i
    exact spread o st (extract p cl i hx hi) hg
  · push Not at hfix
    obtain ⟨g,hg⟩ := hfix
    exact spread o st hx hg

end PairMirror
