import KSFullBalancedUnique

namespace KSProductOpen
open CategoryTheory Opposite KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable (M N : KSSite.Sheaves) {Ω Ψ : Opened}

abbrev values (M : KSSite.Sheaves) (b : Bool) (Ω : Opened) :=
  M.val.obj (op (side b Ω))

instance scalars (b : Bool) (Ω : Opened) :
    Module (KSInvariant.functions (side b Ω)) (values M b Ω) :=
  inferInstanceAs (Module (KSSite.analytic.obj.obj (op (side b Ω)))
    (M.val.obj (op (side b Ω))))

def drop (b : Bool) (h : Ω ≤ Ψ) :
    values M b Ψ →ₛₗ[KSInvariant.cut (upper b h)] values M b Ω where
  toFun x := M.val.map (homOfLE (upper b h)).op x
  map_add' _ _ := map_add (M.val.map (homOfLE (upper b h)).op).hom _ _
  map_smul' _ _ := map_smul (M.val.map (homOfLE (upper b h)).op).hom _ _

theorem dropSelf (b : Bool) (x : values M b Ω) :
    drop M b (le_refl Ω) x=x :=
  PresheafOfModules.map_id_apply M.val _ x

theorem dropTwice (b : Bool) {Θ : Opened} (h : Ω ≤ Ψ) (k : Ψ ≤ Θ) (x : values M b Θ) :
    drop M b h (drop M b k x)=drop M b (h.trans k) x :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE (upper b k)).op
    (homOfLE (upper b h)).op x).symm

abbrev level (Ω : Opened) :=
  box (includeAt false Ω) (includeAt true Ω) (values M false Ω) (values N true Ω)

def word (x : values M false Ω) (y : values N true Ω) : level M N Ω :=
  pair (includeAt false Ω) (includeAt true Ω) x y

end
end KSProductOpen