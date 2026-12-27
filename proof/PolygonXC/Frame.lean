module

public import PolygonXC.Cross
public import PolygonXC.Ledger

/-! Five consecutive intervals per block. The middle interval is retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

variable {I K : Type} [LinearOrder I] [LinearOrder K]

structure Frame (I K : Type) [LinearOrder I] [LinearOrder K] where
  L : K → Fin 5 → I
  R : K → Fin 5 → I
  strict : ∀ i j, L i j < R i j
  next : ∀ i a b, a < b → R i a < L i b
  apart : ∀ i j, i < j → ∀ a b, R i a < L j b

namespace Frame

variable (q : Frame I K) (p : Axis I)

def span (f : I → ℝ) (i : K) (a : Fin 5) := f (q.R i a) - f (q.L i a)
def area (i : K) (a : Fin 5) := q.span p.x i a * q.span p.s i a
def cap (i : K) := q.area p i 2

def Has (i : K) (v : I) := q.L i 2 ≤ v ∧ v ≤ q.R i 2

theorem low (i : K) : q.Has i (q.L i 2) := ⟨le_rfl,(q.strict i 2).le⟩
theorem high (i : K) : q.Has i (q.R i 2) := ⟨(q.strict i 2).le,le_rfl⟩

theorem ordered {i j : K} {v w : I} (hi : q.Has i v) (hj : q.Has j w) (h : i < j) :
    v < w := hi.2.trans_lt ((q.apart i j h 2 2).trans_le hj.1)

theorem wide (i : K) (j : Fin 5) : 0 < q.span p.x i j :=
  sub_pos.mpr (p.mx (q.strict i j))

theorem steep (i : K) (j : Fin 5) : 0 < q.span p.s i j :=
  sub_pos.mpr (p.ms (q.strict i j))

theorem cap_pos (i : K) : 0 < q.cap p i := mul_pos (q.wide p i 2) (q.steep p i 2)

theorem local_le {i : K} {v w : I} (hv : q.Has i v) (hw : q.Has i w) :
    p.d v w ≤ q.cap p i := p.bound hv.1 hv.2 hw.1 hw.2

def rev : Frame Iᵒᵈ Kᵒᵈ where
  L i j := q.R i j.rev
  R i j := q.L i j.rev
  strict i j := q.strict i j.rev
  next i a b h := q.next i b.rev a.rev (Fin.rev_lt_rev.mpr h)
  apart i j h a b := q.apart j i h b.rev a.rev

@[simp] theorem rev_has (i : Kᵒᵈ) (v : Iᵒᵈ) : q.rev.Has i v ↔ q.Has i v := by
  constructor <;> intro h <;> exact ⟨h.2,h.1⟩

theorem rev_span (f : I → ℝ) (i : Kᵒᵈ) (j : Fin 5) :
    q.rev.span (fun k => -f k) i j = q.span f i j.rev := by
  change -f (q.L i j.rev) - -f (q.R i j.rev) = _
  exact neg_sub_neg _ _

@[simp] theorem mirror_cap (i : Kᵒᵈ) : q.rev.cap p.mirror i = q.cap p i := by
  change (-p.x (q.L i 2) - -p.x (q.R i 2)) * (-p.s (q.L i 2) - -p.s (q.R i 2)) = _
  rw [neg_sub_neg, neg_sub_neg]
  rfl

@[simp] theorem dual_cap (i : Kᵒᵈ) : q.rev.cap p.dual i = q.cap p i := by
  change (-p.s (q.L i 2) - -p.s (q.R i 2)) * (-p.x (q.L i 2) - -p.x (q.R i 2)) = _
  rw [neg_sub_neg, neg_sub_neg, mul_comm]
  rfl

/-- Estimates before choosing the line at which a comparison is sharp. -/
structure Law (W : K → ℝ) : Prop where
  pos : ∀ i, 0 < W i
  up : ∀ {i t j}, i ≤ t → t < j → ∀ {a b}, q.Has i a → q.Has j b →
    W t * q.cap p i ≤ p.d b a * W i
  down : ∀ {l t k}, l ≤ t → t < k → ∀ {a b}, q.Has k a → q.Has l b →
    W t * q.cap p k ≤ p.d b a * W k
  join : ∀ {i j l t}, i ≤ t → l ≤ t → t < j → ∀ {a b c e},
    q.Has i a → q.Has j b → q.Has j c → q.Has l e →
    W t * q.cap p i * p.d b c ≤ p.d b a * p.d e c * W i

end Frame
end PolygonXC
