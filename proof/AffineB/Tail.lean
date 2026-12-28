module

public import AffineB.Prefix

/-! A triangular change of the remaining fourteen slots. It is invertible without using the fourth pivot. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

structure TailIn (K : Type) where
  e : Low K
  g : K
  t : Low K
  w : K
  r : Low K
  m : K
  n : K
  c : K

structure TailOut (K : Type) where
  α : K
  u : Low K
  u₀ : K
  v : Low K
  v₀ : K
  β : K
  r : Low K
  r₀ : K

variable {K : Type} [Field K]

def convert (s : Source K) (t : TailIn K) : TailOut K :=
  let α := t.g-s.a.b
  let k := t.w-s.c₀*t.g
  let l := t.n-s.d₀*s.c₀
  let β := t.m-s.d₀*t.w-l*s.a.b
  ⟨α,t.e-s.b-α • s.j,k-s.d₀-α*s.c₀,t.t-s.c₀ • t.e-k • s.j,l-k*s.c₀,
   β,t.r-s.d₀ • t.t-l • s.b-β • s.j,t.c-l*s.d₀-β*s.c₀⟩

def undo (s : Source K) (t : TailOut K) : TailIn K :=
  let k := t.u₀+t.α*s.c₀+s.d₀
  let l := t.v₀+k*s.c₀
  let g := t.α+s.a.b
  let w := k+s.c₀*g
  let n := l+s.d₀*s.c₀
  let m := t.β+l*s.a.b+s.d₀*w
  let e := t.u+t.α • s.j+s.b
  let f := t.v+k • s.j+s.c₀ • e
  let r := t.r+t.β • s.j+l • s.b+s.d₀ • f
  let c := t.r₀+t.β*s.c₀+l*s.d₀
  ⟨e,g,f,w,r,m,n,c⟩

theorem undo_convert (s : Source K) (t : TailIn K) : undo s (convert s t) = t := by
  simp [undo,convert]

theorem convert_undo (s : Source K) (t : TailOut K) : convert s (undo s t) = t := by
  simp [undo,convert]

end
end MultiplicationBudget.AffineB
