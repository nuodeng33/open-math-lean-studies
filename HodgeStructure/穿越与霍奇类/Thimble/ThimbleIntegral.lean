import ThimbleTriad
namespace Thimble

variable {H R S G : Type*} [AddCommGroup H] [AddCommGroup R] [Group G]

variable {E D A B : Type*} [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup A] [AddCommGroup B]

/-- Vertical maps forget torsion. The two requirements on their kernels
encode the natural isomorphism on the torsion subgroups. -/
structure Reduction (E D A B : Type*) [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup A] [AddCommGroup B] where
  mark : E →+ D
  left : E →+ A
  right : D →+ B
  outer : A →+ B
  commutes : ∀ x, outer (left x) = right (mark x)
  adjust : ∀ z, right z = 0 → ∃ x, left x = 0 ∧ mark x = z
  rigid : ∀ x, left x = 0 → mark x = 0 → x = 0

variable (r : Reduction E D A B)

theorem correct_torsion (x : E) (d : D) (hd : r.outer (r.left x) = r.right d) :
    ∃ y, r.left y = r.left x ∧ r.mark y = d := by
  have h0 : r.right (d-r.mark x) = 0 := by
    rw [map_sub,← r.commutes,hd,sub_self]
  obtain ⟨t,ht,hw⟩ := r.adjust _ h0
  exact ⟨t+x,by rw [map_add,ht,zero_add],by rw [map_add,hw,sub_add_cancel]⟩

theorem only_lift (x y : E) (hx : r.left x = r.left y) (hz : r.mark x = r.mark y) :
    x = y := by
  apply sub_eq_zero.mp
  exact r.rigid (x-y) (by rw [map_sub,hx,sub_self]) (by rw [map_sub,hz,sub_self])

theorem exact_mark (a : A) (d : D) (hd : r.outer a = r.right d)
    (h : ∃ x, r.left x = a) : ∃! y, r.left y = a ∧ r.mark y = d := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,hy⟩ := correct_torsion r x d hd
  exact ⟨y,hy,fun z hz => only_lift r z y (hz.1.trans hy.1.symm) (hz.2.trans hy.2.symm)⟩

variable (p : Probe G H) {K : S → Type*} [∀ s, AddCommGroup (K s)]
    (q : ∀ s, K s →+ H) (χ : ∀ s, K s →+ R)

theorem all_periods_one_lift (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (agree : ∀ u, q s u = 0 → χ s u = 0)
    (a : A) (d : D) (hd : r.outer a = r.right d)
    (uct : (∀ u, χ s u = 0) → ∃ x, r.left x = a) :
    ∃! y, r.left y = a ∧ r.mark y = d :=
  exact_mark r a d hd (uct (integer_periods p q χ tr h s agree))

theorem whole_fiber (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (agree : ∀ u, q s u = 0 → χ s u = 0)
    (d : D) (Hdg : A → Prop)
    (base : ∃! a, Hdg a ∧ r.outer a = r.right d)
    (uct : ∀ a, Hdg a → r.outer a = r.right d →
      (∀ u, χ s u = 0) → ∃ x, r.left x = a) :
    ∃! y, Hdg (r.left y) ∧ r.mark y = d := by
  obtain ⟨a,ha,unique⟩ := base
  obtain ⟨y,hy,hu⟩ := all_periods_one_lift r p q χ tr h s agree a d ha.2 (uct a ha.1 ha.2)
  refine ⟨y,⟨hy.1.symm ▸ ha.1,hy.2⟩,?_⟩
  rintro x ⟨hx,hm⟩
  exact hu x ⟨unique (r.left x) ⟨hx,by rw [r.commutes,hm]⟩,hm⟩

end Thimble
