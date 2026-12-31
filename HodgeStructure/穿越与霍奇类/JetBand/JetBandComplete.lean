import JetBandKernel

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}
variable {D : Step F G} {E : Step G H} {n k d u v c : ℕ}
  {U V W Z : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]

/-- U and V are the cochains of the two rows on the right of the
square. W contains the shared truncations. The first component can
be retained exactly while a boundary in V corrects the second. -/
structure Square (M : Boundary D E n k d u v c)
    (U V W Z : Type*) [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup Z] where
  ambient : (ℕ → A) →+ U
  restrict : (ℕ → A) →+ V
  down : U →+ W
  right : V →+ W
  delta : Z →+ V
  ca : AddSubgroup U
  cb : AddSubgroup V
  boundary : ∀ z, delta z ∈ cb
  lift : ∀ x y, x ∈ ca → y ∈ cb → down x = right y →
    ∃ w, ambient w = x ∧ restrict w = y ∧ ∀ i, diff D w i ∈ M.mid i
  invisible : ∀ w, (∀ i, w i ∈ M.lo i) → ambient w = 0 ∧ restrict w = 0

variable {M : Boundary D E n k d u v c} (S : Square M U V W Z)

theorem complete_square (hd : n ≤ d) (p : Room d u v c k)
    {x : U} {y : V} (hx : x ∈ S.ca) (hy : y ∈ S.cb)
    (matched : S.down x = S.right y) :
    ∃ w, diff D w = 0 ∧ S.ambient w = x ∧ S.restrict w = y := by
  obtain ⟨w,ha,hb,hbnd⟩ := S.lift x y hx hy matched
  obtain ⟨t,ht,ht'⟩ := kernel_exact M hd p hbnd (M.sq w)
  obtain ⟨ha',hb'⟩ := S.invisible t ht
  refine ⟨w-t,?_,?_,?_⟩
  · rw [map_sub,ht',sub_self]
  · rw [map_sub,ha',sub_zero,ha]
  · rw [map_sub,hb',sub_zero,hb]

theorem complete_classes (hd : n ≤ d) (p : Room d u v c k)
    {x : U} {y : V} (hx : x ∈ S.ca) (hy : y ∈ S.cb)
    (matched : ∃ z, S.down x - S.right y = S.right (S.delta z)) :
    ∃ w, diff D w = 0 ∧ S.ambient w = x ∧ ∃ z, S.restrict w = y + S.delta z := by
  obtain ⟨z,hz⟩ := matched
  have h : S.down x = S.right (y+S.delta z) := by
    rw [map_add,← hz, add_sub_cancel]
  obtain ⟨w,hw,ha,hb⟩ := complete_square S hd p hx (S.cb.add_mem hy (S.boundary z)) h
  exact ⟨w,hw,ha,z,hb⟩

theorem four_complete {N : Boundary D E 4 3 d 2 1 (27*d^2-1)}
    (Q : Square N U V W Z) (hd : 324 ≤ d)
    {x : U} {y : V} (hx : x ∈ Q.ca) (hy : y ∈ Q.cb)
    (matched : ∃ z, Q.down x - Q.right y = Q.right (Q.delta z)) :
    ∃ w, diff D w = 0 ∧ Q.ambient w = x ∧ ∃ z, Q.restrict w = y + Q.delta z :=
  complete_classes Q (by omega) (room_four hd) hx hy matched

end JetBand
