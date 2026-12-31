import CurvePacking

namespace CurveTensor
variable {I V B : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

def weight (Q : V →+ V →+ ℤ) (es : List (Edge I V)) (t : I → V) : ℤ :=
  price (cost Q id t) es

omit [DecidableEq I] in
theorem weight_cons (Q : V →+ V →+ ℤ) (e : Edge I V) (es : List (Edge I V)) (t : I → V) :
    weight Q (e :: es) t = - Q (t e.i) (t e.j) * weight Q es t := by
  simp [weight,price,cost]

theorem weight_off (Q : V →+ V →+ ℤ) (es : List (Edge I V)) (t : I → V)
    {i : I} (hi : ¬ Ends es i) (a : V) :
    weight Q es (Function.update t i a) = weight Q es t := by
  unfold weight price
  refine congrArg List.prod (List.map_congr_left ?_)
  intro e he
  have hl : e.i ≠ i := fun h => hi ⟨e,he,.inl h.symm⟩
  have hr : e.j ≠ i := fun h => hi ⟨e,he,.inr h.symm⟩
  simp only [cost,id_eq,Function.update_of_ne hl,Function.update_of_ne hr]

theorem weight_on (Q : V →+ V →+ ℤ) {es : List (Edge I V)} {S : I → Prop}
    (hm : Matches S es) (t : I → V) {i : I} (hi : Ends es i) (a b : V) :
    weight Q es (Function.update t i (a+b)) =
      weight Q es (Function.update t i a) + weight Q es (Function.update t i b) := by
  induction es generalizing S with
  | nil => simp [Ends] at hi
  | cons e es ih =>
    obtain ⟨⟨hne,_,_⟩,hrest⟩ := hm
    simp only [weight_cons]
    by_cases hl : e.i = i
    · subst i
      have ho := clean hrest (i := e.i) (.inl rfl)
      simp only [weight_off Q es t ho, Function.update_self,
        Function.update_of_ne (Ne.symm hne), map_add Q,AddMonoidHom.add_apply,
        neg_add,add_mul]
    by_cases hr : e.j = i
    · subst i
      have ho := clean hrest (i := e.j) (.inr (.inl rfl))
      simp only [weight_off Q es t ho, Function.update_self,
        Function.update_of_ne hne, map_add,neg_add,add_mul]
    have hs : Ends es i := by
      obtain ⟨f,hf,h⟩ := hi
      rcases List.mem_cons.mp hf with rfl|hh
      · exact (h.elim (Ne.symm hl) (Ne.symm hr)).elim
      · exact ⟨f,hh,h⟩
    simp only [Function.update_of_ne hl, Function.update_of_ne hr,
      ih hrest hs,mul_add]

def AdditiveSlots (F : Forms I V B) : Prop :=
  ∀ t i a b, F (Function.update t i (a+b)) =
    F (Function.update t i a) + F (Function.update t i b)

def asMulti {F : Forms I V B} (h : AdditiveSlots F) :
    MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B :=
  MultilinearMap.mk' F h (fun t i n x =>
    map_zsmul (AddMonoidHom.mk' (fun a => F (Function.update t i a)) (h t i)) n x)

theorem factors_test {Q : V →+ V →+ ℤ} {j : ℕ} {F : Forms I V B}
    (hf : F ∈ factors Q id j) :
    AdditiveSlots F ∧ ∀ t, CanDelete Q j t → F t = 0 := by
  induction hf using AddSubgroup.closure_induction with
  | zero => exact ⟨fun _ _ _ _ => (zero_add _).symm,fun _ _ => rfl⟩
  | add f g _ _ h k =>
    refine ⟨?_,?_⟩
    · intro t i a b
      simp only [Pi.add_apply,h.1 t i a b,k.1 t i a b]
      abel
    · intro t ht
      rw [Pi.add_apply,h.2 t ht,k.2 t ht,zero_add]
  | neg f _ h =>
    refine ⟨?_,?_⟩
    · intro t i a b
      simp only [Pi.neg_apply,h.1 t i a b,neg_add]
    · intro t ht
      rw [Pi.neg_apply,h.2 t ht,neg_zero]
  | mem f hf =>
    obtain ⟨es,G,hj,hm,ha,hb,rfl⟩ := hf
    refine ⟨?_,?_⟩
    · intro t i a b
      have he : indices (fun _ => False) es i ↔ Ends es i := by simp [marked]
      change weight _ _ _ • G _ = weight _ _ _ • G _ + weight _ _ _ • G _
      simp only [id_eq]
      by_cases hi : Ends es i
      · rw [weight_on Q hm t hi,ha i (he.mpr hi),ha i (he.mpr hi),
          ha i (he.mpr hi),add_smul]
      · rw [weight_off Q es t hi,weight_off Q es t hi,weight_off Q es t hi,
          hb i (mt he.mp hi),smul_add]
    · intro t ht
      dsimp only
      rw [price_zero hm hj ht,zero_smul]

end CurveTensor
