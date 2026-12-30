import KSFullRegularSupport

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

/-- A local section test. For product-valued sections, the test is
applied throughout a common open set, separately at each index. -/
structure Model (M : Type) [AddCommGroup M] [Module ℂ M] where
  ok : V → (V → M) → Prop
  constant : ∀ p x, ok p (fun _ => x)
  add : ∀ {p u v}, ok p u → ok p v → ok p (u+v)
  scale : ∀ {p f u}, germ p f → ok p u → ok p (fun z => f z • u z)
  equal : ∀ {p u v}, ok p u → (u =ᶠ[𝓝 p] v) → ok p v

def simple (M : Type) [AddCommGroup M] [Module ℂ M] : Model M where
  ok := FiniteAt
  constant _ _ := .constant _
  add := FiniteAt.add
  scale := FiniteAt.scale
  equal := FiniteAt.equal

def each (I M : Type) [AddCommGroup M] [Module ℂ M] : Model (I → M) where
  ok p u := ∀ i, FiniteAt p (fun z => u z i)
  constant _ _ _ := .constant _
  add u v i := (u i).add (v i)
  scale h u i := .scale h (u i)
  equal u e i := (u i).equal (e.mono fun _ g => congrFun g i)

variable {S : Model M} {T : Model N} {U : Model R}

structure Morph (S : Model M) (T : Model N) (F : V → M →+ N) : Prop where
  scales : ∀ z (r : ℂ) x, F z (r • x)=r • F z x
  sends : ∀ {p u}, S.ok p u → T.ok p (fun z => F z (u z))

theorem Morph.comp {F : V → M →+ N} {G : V → N →+ R} (h : Morph T U G) (t : Morph S T F) :
    Morph S U (fun z => (G z).comp (F z)) := by
  refine ⟨?_,fun e => h.sends (t.sends e)⟩
  intro z r x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,t.scales,h.scales]

theorem Morph.constant {F : V → M →+ N} (h : Morph S T F) (p : V) (x : M) :
    T.ok p (fun z => F z x) := h.sends (S.constant p x)

end
end KSRegular