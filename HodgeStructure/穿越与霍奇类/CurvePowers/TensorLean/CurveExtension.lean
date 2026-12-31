import CurveProduct

/-! Integral factorization is equivalent to extension with the deletion test. -/
namespace CurveTensor
variable {I V W B : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup B]

omit [AddCommGroup V] [AddCommGroup W] in
theorem erase_twice [Zero V] [Zero W] (es : List (Edge I V))
    (f : Edge I V → ℤ) (hf : ∀ e, f (eraseAux V (eraseAux W e)) = f e) :
    price f ((es.map (eraseAux W)).map (eraseAux V)) = price f es := by
  unfold price
  rw [List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun e _ => hf e))

theorem extend_factors [DecidableEq I] (Q : V →+ V →+ ℤ) (R : W →+ W →+ ℤ)
    (u : V →+ W) (p : W →+ V) (h : ∀ x y, R (u x) (u y) = Q x y)
    (hr : ∀ x, p (u x) = x) (j : ℕ) {F : Forms I V B} (hF : F ∈ factors Q id j) :
    ∃ G : Forms I W B, G ∈ factors R id j ∧ ∀ t, G (u ∘ t) = F t := by
  induction hF using AddSubgroup.closure_induction with
  | zero => exact ⟨0,AddSubgroup.zero_mem _,fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨f',hf',ht⟩ := hf
    obtain ⟨g',hg',hu⟩ := hg
    exact ⟨f'+g',AddSubgroup.add_mem _ hf' hg',
      fun t => congrArg₂ (· + ·) (ht t) (hu t)⟩
  | neg f _ hf =>
    obtain ⟨f',hf',ht⟩ := hf
    exact ⟨-f',AddSubgroup.neg_mem _ hf',fun t => congrArg Neg.neg (ht t)⟩
  | mem f hf =>
    obtain ⟨es,G,hj,hm,ha,hb,rfl⟩ := hf
    let ys := es.map (eraseAux W)
    refine ⟨(fun t => price (cost R id t) ys • G (p ∘ t)),?_,?_⟩
    · apply AddSubgroup.subset_closure
      refine ⟨ys,(fun t => G (p ∘ t)),?_,?_,?_,?_,?_⟩
      · simpa only [ys,List.length_map] using hj
      · exact (erase_match _ _).mpr hm
      · intro i hi t a
        rw [show indices (fun _ => False) ys = _ from erase_indices es _] at hi
        dsimp only
        rw [Function.comp_update,ha i hi]
      · intro i hi t a b
        rw [show indices (fun _ => False) ys = _ from erase_indices es _] at hi
        dsimp only
        rw [Function.comp_update,Function.comp_update,Function.comp_update,map_add,hb i hi]
      · rfl
    intro t
    have hp : p ∘ (u ∘ t) = t := by funext i; exact hr (t i)
    have hq : price (cost R id (u ∘ t)) ys = price (cost Q id t) es := by
      change price (cost R (fun t => u ∘ t) t) (es.map (eraseAux W)) = _
      rw [← erase_price Q R u h]
      exact erase_twice _ _ (fun _ => rfl)
    dsimp only
    rw [hp,hq]
    rfl

open Handle in
theorem extension_iff [LinearOrder I] [Fintype I]
    {Q : V →+ V →+ ℤ} (hq : ∀ a, Q a a = 0) (j : ℕ)
    (f : Forms I V B) :
    f ∈ factors Q id j ↔
      ∃ F : MultilinearMap (RingHom.id ℤ) (fun _ : I => Ambient I V) B,
        (∀ y, CanDelete (form Q) j y → F y = 0) ∧
        (∀ t, F (liftWords t) = f t) := by
  constructor
  · intro hf
    obtain ⟨G,hg,hr⟩ :=
      extend_factors Q (form Q) (up I) (AddMonoidHom.fst _ _) (preserve Q)
        (fun _ => rfl) j hf
    exact ⟨asMulti (factors_test hg).1,(factors_test hg).2,hr⟩
  · rintro ⟨F,hf,h⟩
    exact (funext h : (fun t => F (liftWords t)) = f) ▸ from_extension hq j F hf

end CurveTensor
