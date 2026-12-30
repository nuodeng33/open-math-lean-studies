import KSFullPreciseWhole

namespace KSIncidence
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (diagram seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPrecise (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite

def left (u : Objects Ambient) : Vertex → Ambient :=
  ![u.center false,u.center true,u.west false,u.east false,
    u.east true,u.west true,u.root,u.finish]

def right (u : Objects Ambient) : Vertex → Ambient :=
  ![u.center false,u.center true,u.east false,u.west false,
    u.west true,u.east true,u.finish,u.root]

def horizontal {U : Objects Ambient} (x : Arrows U) :
    (e : Edge) → ShiftedHom (left U (src e)) (left U (dst e)) (1:ℤ)
  | ⟨0,_⟩ => x.α false
  | ⟨1,_⟩ => x.α true
  | ⟨2,_⟩ => x.β false false
  | ⟨3,_⟩ => x.β true false
  | ⟨4,_⟩ => x.β false true
  | ⟨5,_⟩ => x.β true true
  | ⟨6,_⟩ => x.γ false false
  | ⟨7,_⟩ => x.γ false true
  | ⟨8,_⟩ => x.γ true false
  | ⟨9,_⟩ => x.γ true true
  | ⟨10,_⟩ => x.δ false
  | ⟨11,_⟩ => x.δ true
  | ⟨n+12,h⟩ => False.elim (by omega)

def vertical {U : Objects Ambient} (x : Arrows U) :
    (e : Edge) → ShiftedHom (right U (dst e)) (right U (src e)) (1:ℤ)
  | ⟨0,_⟩ => x.δ false
  | ⟨1,_⟩ => x.δ true
  | ⟨2,_⟩ => x.γ false false
  | ⟨3,_⟩ => x.γ true false
  | ⟨4,_⟩ => x.γ false true
  | ⟨5,_⟩ => x.γ true true
  | ⟨6,_⟩ => x.β false false
  | ⟨7,_⟩ => x.β false true
  | ⟨8,_⟩ => x.β true false
  | ⟨9,_⟩ => x.β true true
  | ⟨10,_⟩ => x.α false
  | ⟨11,_⟩ => x.α true
  | ⟨n+12,h⟩ => False.elim (by omega)

end
end KSIncidence