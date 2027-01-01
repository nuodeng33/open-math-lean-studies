import NodeJumpIdeal

/-! A joint Lie relation and its two factor kernels. -/

namespace NodeJump
variable {I K : Type*} [Fintype I] [Field K]

abbrev Pairs (I K : Type*) := Tables I K → Tables I K → Prop

def side (R : Pairs I K) : Set (Tables I K) := { x | ∃ y, R x y }
def core (R : Pairs I K) : Set (Tables I K) := { x | R x 0 }
def swap (R : Pairs I K) : Pairs I K := fun y x => R x y

structure Joint (R : Pairs I K) (v w : Tables I K) : Prop where
  origin : R 0 0
  scalar : ∀ {x y}, R x y → ∀ t : K, R (fun p => t * x p) (fun p => t * y p)
  sub : ∀ {x y u z}, R x y → R u z → R (fun p => x p - u p) (fun p => y p - z p)
  Lie : ∀ {x y u z}, R x y → R u z → R (bracket x u) (bracket y z)
  eig : ∀ {x y}, R x y → R (fun p => v p * x p) (fun p => w p * y p)
  tr : TraceFree (side R)
  tr' : TraceFree (side (swap R))

variable {R : Pairs I K} {v w : Tables I K}

theorem reverse (h : Joint R v w) : Joint (swap R) w v := by
  refine ⟨h.origin,?_,?_,?_,?_,h.tr',h.tr⟩
  · exact fun e t => h.scalar e t
  · exact fun e f => h.sub e f
  · exact fun e f => h.Lie e f
  exact fun e => h.eig e

theorem side_lin (h : Joint R v w) : Lin (side R) := by
  constructor
  · rintro x ⟨y,hxy⟩ u ⟨z,huz⟩ t
    exact ⟨_,h.sub hxy (h.scalar huz t)⟩
  rintro x ⟨y,hxy⟩ t
  exact ⟨_,h.scalar hxy t⟩

theorem side_stable (h : Joint R v w) : Stable (side R) v := by
  rintro x ⟨y,hxy⟩
  exact ⟨_,h.eig hxy⟩

theorem side_closed (h : Joint R v w) : ClosedBracket (side R) := by
  rintro x ⟨y,hxy⟩ u ⟨z,huz⟩
  exact ⟨_,h.Lie hxy huz⟩

theorem core_lin (h : Joint R v w) : Lin (core R) := by
  have sm (t : K) : (fun p => t * (0 : Tables I K) p) = 0 := by ext; simp
  constructor
  · intro x hx u hu t
    have e := h.sub (show R x 0 from hx) (h.scalar (show R u 0 from hu) t)
    have b : (fun p => (0 : Tables I K) p - t * (0 : Tables I K) p) = 0 := by
      ext
      simp
    rw [b] at e
    exact e
  intro x hx t
  have e := h.scalar (show R x 0 from hx) t
  rw [sm] at e
  exact e

theorem core_stable (h : Joint R v w) : Stable (core R) v := by
  intro x hx
  have e := h.eig (show R x 0 from hx)
  have a : (fun p => w p * (0 : Tables I K) p) = 0 := by ext; simp
  rw [a] at e
  exact e

theorem core_absorb (h : Joint R v w) : Absorb (side R) (core R) := by
  rintro x hx y ⟨z,hy⟩
  have a : bracket (0 : Tables I K) z = 0 := by ext; simp [bracket]
  have b : bracket z (0 : Tables I K) = 0 := by ext; simp [bracket]
  have e := h.Lie (show R x 0 from hx) hy
  have f := h.Lie hy (show R x 0 from hx)
  rw [a] at e
  rw [b] at f
  exact ⟨e,f⟩

theorem core_tr (h : Joint R v w) : TraceFree (core R) := by
  intro x hx
  exact h.tr _ ⟨0,hx⟩

variable [DecidableEq I]

theorem other (h : Joint R v w) (hs : ContainsSL (side R))
    (hu : ∀ x ∈ side (swap R), x ∈ core (swap R)) : ContainsSL (core R) := by
  apply diagonal hs (core_absorb h)
  intro i j hij
  obtain ⟨y,hy⟩ := (hs i j hij).1
  have e := h.sub hy (show R 0 y from hu y ⟨_,hy⟩)
  have a : (fun p => elt i j p - (0 : Tables I K) p) = elt i j := by ext; simp
  have b : (fun p => y p - y p) = 0 := by ext; simp
  rw [a,b] at e
  exact e

end NodeJump
