import SwPair

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

def down (b : H →ₗ[K] V) (t : V →ₗ[K] H) :
    Module.End K H →ₗ[K] Module.End K V where
  toFun A := b.comp (A.comp t)
  map_add' A C := by ext z; exact map_add b _ _
  map_smul' r A := by ext z; exact map_smul b _ _

def up (b : H →ₗ[K] V) (t : V →ₗ[K] H) :
    Module.End K V →ₗ[K] Module.End K H where
  toFun x := t.comp (x.comp b)
  map_add' x y := by ext z; exact map_add t _ _
  map_smul' r x := by ext z; exact map_smul t _ _

def enters (b : H →ₗ[K] V) (t : V →ₗ[K] H)
    (L : Submodule K (Module.End K H)) : Submodule K (Module.End K V) :=
  L.map (down b t)

def returns (b : H →ₗ[K] V) (t : V →ₗ[K] H)
    (L : Submodule K (Module.End K H)) : Submodule K (Module.End K V) :=
  L.comap (up b t)

theorem down_apply (h : V) : down b t A h = b (A (t h)) := rfl

theorem up_apply (h : H) : up b t x h = t (x (b h)) := rfl

end ScaleWords
