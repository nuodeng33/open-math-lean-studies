import KSFullLifting

namespace KSKoszul

variable {A : Atlas}

theorem Pure.add {M : Type*} [AddCommGroup M] {n : ℕ} {H Q : Both M}
    (h : Pure n H) (q : Pure n Q) : Pure n (H+Q) := by
  funext i j
  simp only [part,Pi.add_apply]
  split
  · rfl
  · rename_i e
    rw [h.vanish e,q.vanish e,add_zero]

theorem closedLast {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : R × R) {H : Both M} (h : Pure 4 H) : product f g H = 0 := by
  have e := upOne f g H 4
  rw [h] at e
  funext j k
  have b : ∀ i : Fin 4, wt i ≤ 2 := by decide
  have bj := b j
  have bk := b k
  rw [e,part,ite_eq_right (by omega)]
  rfl

theorem endSlot {M : Type*} [AddCommGroup M] (m : M) :
    Pure 4 (bottom (bottom m)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [part,bottom,wt]

namespace Atlas

def initial (A : Atlas) (a : ∀ i : A.I 0, (A.loc 0 i).M) : A.Row 0 := fun i => bottom (bottom (a i))
def same (A : Atlas) (a b : A.Row 0) := ∀ i, combined (A.loc 0 i).f (A.loc 0 i).g (a i 3 3 - b i 3 3)
def live (A : Atlas) (a : A.Row 0) := ∃ i, ¬ combined (A.loc 0 i).f (A.loc 0 i).g (a i 3 3)

theorem initialHom (a : ∀ i : A.I 0, (A.loc 0 i).M) (i : A.I 0) :
    Pure 4 (A.initial a i) := endSlot _

end Atlas

namespace Descent

variable (D : Descent A)

theorem changeLift {a b : A.Row 0} (ha : ∀ i, Pure 4 (a i))
    (hb : ∀ i, Pure 4 (b i)) (eq : A.same a b) :
    ∃ t, A.hom 3 t ∧ D.D t 0 = a-b := by
  have l (i : A.I 0) := liftDegree (n:=3) (A.loc 0 i).regular (a i-b i)
    ((ha i).sub (hb i)) (closedLast _ _ ((ha i).sub (hb i))) (eq i)
  choose u hu eu using l
  refine ⟨A.one 0 u,?_,?_⟩
  · simpa using A.oneHom _ _ _ hu
  · rw [D.leading _ _ (A.aboveOne _ _),A.selfOne]
    exact funext eu

theorem sameClassExists {a b : A.Row 0} (ha : ∀ i, Pure 4 (a i))
    (hb : ∀ i, Pure 4 (b i)) (eq : A.same a b) (nz : A.live a) (hc : D.compatible a) :
    ∃ x y, D.Cycle x ∧ D.Cycle y ∧ x 0 = a ∧ y 0 = b ∧ D.EqualNonzero x y ∧ D.compatible b := by
  obtain ⟨x,hx,ex⟩ := (D.extend a ha).mpr hc
  obtain ⟨t,ht,et⟩ := D.changeLift ha hb eq
  have ec : D.Cycle (x-D.D t) := ⟨A.homSub hx.1 (D.degree _ _ ht),
    by rw [map_sub,D.square,hx.2,sub_zero]⟩
  have eb : (x-D.D t) 0 = b := by rw [Pi.sub_apply,ex,et,sub_sub_cancel]
  refine ⟨x,x-D.D t,hx,ec,ex,eb,D.nonzeroClasses hx ec ?_ ?_,
      (D.extend _ hb).mp ⟨_,ec,eb⟩⟩
  · rw [sub_sub_cancel]
    exact D.classZero t
  · obtain ⟨i,hi⟩ := nz
    intro hs
    exact hi (ex ▸ hs i)

theorem initialPair {a b : ∀ i : A.I 0, (A.loc 0 i).M}
    (eq : ∀ i, combined (A.loc 0 i).f (A.loc 0 i).g (a i-b i))
    (nz : ∃ i, ¬ combined (A.loc 0 i).f (A.loc 0 i).g (a i))
    (hc : D.compatible (A.initial a)) :
    ∃ x y, D.Cycle x ∧ D.Cycle y ∧ x 0 = A.initial a ∧ y 0 = A.initial b ∧
      D.EqualNonzero x y ∧ D.compatible (A.initial b) :=
  D.sameClassExists (A.initialHom a) (A.initialHom b) eq nz hc

end Descent
end KSKoszul
