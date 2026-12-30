import KSFullHeightActual

namespace KSHeight
open KSSeed KSOuter
open scoped KSOuter.Atlas Matrix Manifold ContDiff
noncomputable section

abbrev factors (s t : Vertex) (a : Joint s t → Pair) :=
  (pair s t).factors (jointSeeds s t) a (handed s t)

def into (s t u v : Vertex) (a : Joint s t → Pair) (b : Joint u v → Pair)
    (L M : Atlas.Multiplier Eight) (x : Ambient Eight) : Prop :=
  ∃ f : ∀ p, MapFibre (factors s t a) (factors u v b) L M p,
    regular (factors s t a) (factors u v b) L M (pair s t) x f ∧
    Function.Injective (f (Atlas.project x))

theorem recognizes (s t u v : Vertex) (a : Joint s t → Pair) (b : Joint u v → Pair)
    (L M : Atlas.Multiplier Eight) (x : Ambient Eight) :
    into s t u v a b L M x ↔ (source s t a).accepts (source u v b) L M (pair s t) x := by
  rw [Data.accepts,matching,matching]
  rfl

theorem separate (s t u v : Vertex) (a : Joint s t → Pair) (b : Joint u v → Pair)
    (L M : Atlas.Multiplier Eight) (hL : flat L) (hM : flat M)
    (x y : Ambient Eight) (hx : Atlas.levelAt (pair s t) x) (hy : Atlas.levelAt (pair u v) y)
    (e : carrier (pair s t) x = carrier (pair u v) y)
    (p : into s t u v a b L M x) (q : into u v s t b a M L y) :
    s=u ∧ t=v := by
  exact identify s t u v a b (Data.profile _ _ L M _ _ _ _ hx hy
    ((recognizes _ _ _ _ _ _ _ _ _).mp p) ((recognizes _ _ _ _ _ _ _ _ _).mp q) hL hM e)

theorem disjoint (s t u v : Vertex) (a : Joint s t → Pair) (b : Joint u v → Pair)
    (L M : Atlas.Multiplier Eight) (hL : flat L) (hM : flat M)
    (x y : Ambient Eight) (hx : Atlas.levelAt (pair s t) x) (hy : Atlas.levelAt (pair u v) y)
    (d : s ≠ u ∨ t ≠ v) :
    ¬(carrier (pair s t) x = carrier (pair u v) y ∧
      into s t u v a b L M x ∧ into u v s t b a M L y) := by
  rintro ⟨e,p,q⟩
  obtain ⟨rfl,rfl⟩ := separate s t u v a b L M hL hM x y hx hy e p q
  exact d.elim (fun h => h rfl) (fun h => h rfl)

theorem allSources (s t : Vertex) (a : Joint s t → Pair) (L : Atlas.Multiplier Eight)
    (hL : flat L) (x : Ambient Eight) (hx : Atlas.levelAt (pair s t) x) :
    ContMDiffVectorBundle ω (Atlas.Column (Joint s t))
      (Atlas.bundle (factors s t a) L).Fiber 𝓘(ℂ,Ambient Eight) ∧
    (∀ p, Module.finrank ℂ ((Atlas.bundle (factors s t a) L).Fiber p) =
      2^(4-2*level s) * 2^(4-2*level t)) ∧
    (Atlas.leaf (pair s t) x = carrier (pair s t) x) ∧
    (∀ f : ∀ p, Atlas.EndFibre (factors s t a) L p,
      Atlas.holomorphicOn (factors s t a) L (pair s t) x f →
      ∃ c : ℂ, ∀ p ∈ carrier (pair s t) x,
        ∀ z : (Atlas.bundle (factors s t a) L).Fiber p, f p z = c • z) ∧
    (∀ u v : Vertex, ∀ b : Joint u v → Pair, ∀ M : Atlas.Multiplier Eight, flat M →
      ∀ y : Ambient Eight, Atlas.levelAt (pair u v) y →
      carrier (pair s t) x = carrier (pair u v) y →
      into s t u v a b L M x → into u v s t b a M L y → s=u ∧ t=v) := by
  obtain ⟨h,r,c,d,_⟩ := Atlas.allComponents s t x hx a L
  exact ⟨h,r,c,d,fun u v b M e y k => separate s t u v a b L M hL e x y hx k⟩

theorem concrete (s t u v : Vertex) (d : s ≠ u ∨ t ≠ v) :
    ¬(carrier (pair s t) 0 = carrier (pair u v) 0 ∧
      into s t u v 0 0 Atlas.trivial Atlas.trivial 0 ∧
      into u v s t 0 0 Atlas.trivial Atlas.trivial 0) :=
  disjoint _ _ _ _ _ _ _ _ flatTrivial flatTrivial _ _
    (Atlas.nonempty _ _) (Atlas.nonempty _ _) d

end
end KSHeight