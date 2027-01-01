import PlaneRing

noncomputable section
namespace Plane

variable {K T H : Type*} [Field K] [AddCommGroup T] [Module K T]
  [Ring H] [Algebra K H] {A : Table K T H}


/-- The known slot f and the test slot g have orthogonal images. -/
structure Couple (A : Table K T H) where
  f : Slot A
  g : Slot A
  c : K
  ff : ∀ v, f.d (f.f v) = v
  fg : ∀ v, f.d (g.f v) = 0
  gf : ∀ v, g.d (f.f v) = 0
  gg : ∀ v, g.d (g.f v) = c • v

variable (p : Couple A) (t : K)

def scale : K := 1 + t * (t * p.c)

theorem foot (v : T) :
    (combine p.f p.g t).d ((combine p.f p.g t).f v) = scale p t • v := by
  simp [combine,p.ff,p.fg,p.gf,p.gg,scale,add_smul,smul_smul]

def graph (two : (2:K) ≠ 0) (ok : scale p t ≠ 0) : Mirror A where
  u := combine p.f p.g t
  c := scale p t
  r := 2 / scale p t
  nr := div_ne_zero two ok
  nc := ok
  value := div_mul_cancel₀ _ ok
  retr := foot p t

variable (two : (2:K) ≠ 0) (ok : scale p t ≠ 0)

theorem on_known :
    (flip (graph p t two ok)).comp p.f.f =
      p.f.f - (graph p t two ok).r • (p.f.f + t • p.g.f) := by
  ext x
  simp [graph, combine, p.ff, p.gf,flip]

/-- Correspondence classes are only assumed closed under known operations including
linear combinations, evaluation on actual arrows, and the adjoint pairing. -/
structure Operations (A : Table K T H) where
  arrows : Submodule K (T →ₗ[K] H)
  ends : Submodule K (H →ₗ[K] H)
  diag : LinearMap.id ∈ ends
  compose : ∀ m ∈ ends, ∀ f ∈ arrows, m.comp f ∈ arrows
  self : ∀ u : Slot A, u.f ∈ arrows → u.f.comp u.d ∈ ends

variable (o : Operations A)

theorem scaled {f : T →ₗ[K] H} (a : K) (ha : a ≠ 0) (hx : a • f ∈ o.arrows) :
    f ∈ o.arrows := by
  simpa only [inv_smul_smul₀ ha] using o.arrows.smul_mem a⁻¹ hx

theorem transfer (nz : t ≠ 0) (hf : p.f.f ∈ o.arrows)
    (hm : (flip (graph p t two ok)).comp p.f.f ∈ o.arrows) :
    p.g.f ∈ o.arrows := by
  rw [on_known] at hm
  have h : (graph p t two ok).r • (p.f.f + t • p.g.f) ∈ o.arrows := by
    simpa only [sub_sub_cancel] using o.arrows.sub_mem hf hm
  have j := scaled o _ (graph p t two ok).nr h
  apply scaled o _ nz
  simpa only [add_sub_cancel_left] using o.arrows.sub_mem j hf

theorem realized (nz : t ≠ 0) (hf : p.f.f ∈ o.arrows) :
    flip (graph p t two ok) ∈ o.ends ↔ p.g.f ∈ o.arrows := by
  constructor
  · intro hm
    exact transfer p t two ok o nz hf (o.compose _ hm _ hf)
  · intro hg
    have h : (graph p t two ok).u.f ∈ o.arrows :=
      o.arrows.add_mem hf (o.arrows.smul_mem _ hg)
    exact o.ends.sub_mem o.diag (o.ends.smul_mem _ (o.self _ h))

end Plane
