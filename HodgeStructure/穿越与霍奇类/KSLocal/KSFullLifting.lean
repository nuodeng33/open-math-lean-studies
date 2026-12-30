import KSFullGlue

namespace KSKoszul.Descent
variable {A : Atlas} (L : Descent A)

/-- Restriction of the first overlap relation to the transverse intersection. -/
def compatible (a : A.Row 0) := ∀ i, combined (A.loc 1 i).f (A.loc 1 i).g
    (L.D (A.one 0 a) 1 i 3 3)

theorem levelOne {x y : A.Total} (e : x 0 = y 0) (i : A.I 1) :
    combined (A.loc 1 i).f (A.loc 1 i).g (L.D x 1 i 3 3 - L.D y 1 i 3 3) := by
  have h : A.above 1 (x-y) := by
    intro q eq
    rw [show q=0 by omega,Pi.sub_apply,e,sub_self]
  have r := L.leading _ _ h
  rw [map_sub,Pi.sub_apply] at r
  change combined _ _ ((L.D x 1 - L.D y 1) i 3 3)
  rw [r]
  exact productImage _ _ _

theorem necessary {x : A.Total} (hx : L.D x = 0) : L.compatible (x 0) := by
  intro i
  have e := L.levelOne (A.selfOne 0 (x 0)) i
  simpa only [hx,Pi.zero_apply,sub_zero] using e

theorem degreeFive {x : A.Total} (hx : A.hom 5 x) : A.above 1 x := by
  intro q eq
  rw [show q=0 by omega]
  funext i j k
  exact hx _ _ _ _ (by
    have h : ∀ i : Fin 4, wt i ≤ 2 := by decide
    have hj := h j
    have hk := h k
    omega)

theorem fill {p : ℕ} (hp : 0 < p) (ht : p < 5)
    {x : A.Total} (h0 : A.hom 5 x) (hf : A.above p x) (hc : L.D x = 0)
    (hz : p = 1 → ∀ i, combined (A.loc p i).f (A.loc p i).g (x p i 3 3)) :
    ∃ b, A.hom 4 b ∧ A.above p b ∧ A.above (p+1) (x - L.D b) := by
  have hv : A.vertical p (x p) = 0 := by rw [←L.leading _ _ hf,hc]; rfl
  have lifts (i : A.I p) : ∃ u, Pure (4-p) u ∧
      product (A.loc p i).f (A.loc p i).g u = x p i := by
    have hs := A.rowHom h0 p (by omega) i
    rw [show 5-p = 4-p+1 by omega] at hs
    apply liftDegree (A.loc p i).regular _ hs (congrFun hv i)
    by_cases q : p = 1
    · exact hz q i
    rw [h0 p i 3 3 (by change p + 4 ≠ 5; omega)]
    exact combinedZero _ _
  choose u hu eu using lifts
  have ha := A.aboveOne p u
  refine ⟨A.one p u,?_,ha,?_⟩
  · convert A.oneHom p (4-p) u hu using 1
    omega
  intro q hq
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases eq : p=q
  · subst q
    rw [L.leading _ _ ha,A.selfOne]
    exact (funext eu).symm
  rw [hf _ (by omega),L.aboveD ha _ (by omega)]

theorem fillTo (a : A.Row 0) (ha : ∀ i, Pure 4 (a i)) (hc : L.compatible a)
    (n : ℕ) (hn : 0 < n) (ht : n ≤ 5) :
    ∃ x, A.hom 4 x ∧ x 0 = a ∧ A.above n (L.D x) := by
  induction n with
  | zero => omega
  | succ p ih =>
    by_cases e : p=0
    · subst p
      have h0 : A.hom 4 (A.one 0 a) := by simpa using A.oneHom _ _ _ ha
      exact ⟨A.one 0 a,h0,A.selfOne _ _,degreeFive (L.degree _ _ h0)⟩
    obtain ⟨x,hx,ea,ha'⟩ := ih (by omega) (by omega)
    have hz : p=1 → ∀ i, combined (A.loc p i).f (A.loc p i).g (L.D x p i 3 3) := by
      rintro rfl i
      have e' := L.levelOne (ea.trans (A.selfOne 0 a).symm) i
      simpa only [sub_add_cancel] using combinedAdd e' (hc i)
    obtain ⟨b,hb,z,r⟩ := L.fill (by omega : 0<p) ht (L.degree _ _ hx) ha' (L.square x) hz
    exact ⟨x-b,A.homSub hx hb,by rw [Pi.sub_apply,z _ (by omega),sub_zero,ea],
      by rw [map_sub]; exact r⟩

theorem extend (a : A.Row 0) (ha : ∀ i, Pure 4 (a i)) :
    (∃ x, L.Cycle x ∧ x 0 = a) ↔ L.compatible a := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact L.necessary hx.2
  intro hc
  obtain ⟨x,hx,ea,z⟩ := L.fillTo a ha hc 5 (by decide) le_rfl
  exact ⟨x,⟨hx,L.last (L.degree _ _ hx) z (L.square x)⟩,ea⟩

end KSKoszul.Descent
