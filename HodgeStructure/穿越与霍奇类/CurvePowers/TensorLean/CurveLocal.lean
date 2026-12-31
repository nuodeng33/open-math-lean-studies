import CurveComplete

/-! The conclusion now mentions only the original slots and pairing. -/
namespace CurveTensor
variable {I V W B : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup B]

def eraseAux (V : Type*) [Zero V] (e : Edge I W) : Edge I V :=
  ⟨e.i,e.j,0,0,0,0⟩

omit [AddCommGroup W] in
theorem erase_match (s : List (Edge I W)) (S : I → Prop) :
    Matches S (s.map (eraseAux V)) ↔ Matches S s := by
  induction s generalizing S with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, Matches]
    exact and_congr_right (fun _ => ih (enlarge S e))

omit [AddCommGroup W] in
theorem erase_indices (s : List (Edge I W)) (S : I → Prop) :
    indices S (s.map (eraseAux V)) = indices S s := by
  induction s generalizing S with
  | nil => rfl
  | cons e es ih => exact ih (enlarge S e)

theorem erase_price (Q : V →+ V →+ ℤ) (R : W →+ W →+ ℤ) (u : V →+ W)
    (h : ∀ x y, R (u x) (u y) = Q x y) (es : List (Edge I W)) (t : I → V) :
    price (cost Q id t) (es.map (eraseAux V)) = price (cost R (fun t => u ∘ t) t) es := by
  unfold price
  rw [List.map_map]
  have heq : cost Q id t ∘ eraseAux V = cost R (fun t => u ∘ t) t := by
    funext e
    simp [cost, eraseAux,h]
  rw [heq]

theorem factors_source [DecidableEq I] (Q : V →+ V →+ ℤ) (R : W →+ W →+ ℤ) (u : V →+ W)
    (h : ∀ x y, R (u x) (u y) = Q x y) (j : ℕ) :
    factors (B := B) R (fun t : I → V => u ∘ t) j ≤ factors Q id j := by
  apply (AddSubgroup.closure_le _).mpr
  rintro f ⟨es,G,hj,hm,ha,hb,rfl⟩
  apply AddSubgroup.subset_closure
  refine ⟨es.map (eraseAux V), (fun t => G (u ∘ t)), ?_,?_,?_,?_,?_⟩
  · rw [List.length_map]
    exact hj
  · exact (erase_match _ _).mpr hm
  · intro i hi t a
    rw [erase_indices] at hi
    dsimp only
    rw [Function.comp_update,ha i hi]
  · intro i hi t a b
    rw [erase_indices] at hi
    dsimp only
    rw [Function.comp_update,Function.comp_update,Function.comp_update,map_add,hb i hi]
  · funext x
    rw [erase_price Q R u h]
    rfl

open Handle in
theorem from_extension [LinearOrder I] [Fintype I]
    {Q : V →+ V →+ ℤ} (hq : ∀ a, Q a a = 0) (j : ℕ)
    (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => Ambient I V) B)
    (hF : ∀ y, CanDelete (form Q) j y → F y = 0) :
    (fun t : I → V => F (liftWords t)) ∈ factors Q id j := by
  apply factors_source Q (form Q) (up I) (preserve Q) j
  exact integral_pairs (supplied hq) j F hF

end CurveTensor
