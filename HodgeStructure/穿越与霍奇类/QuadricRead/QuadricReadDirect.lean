import QuadricReadSection

noncomputable section

open TensorProduct

namespace QuadricRead

variable {k U V T A B : Type*} [Field k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    [Module k U] [Module k V] [Module k T] [Module k A] [Module k B]

variable {Y Z W H : Type*} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [AddCommGroup H] [Module k Y] [Module k Z] [Module k W] [Module k H]

variable {D : U →ₗ[k] V} {δ : A →ₗ[k] T} {ρ : B →ₗ[k] T}
    {d₀ : Y →ₗ[k] Z} {d₁ : Z →ₗ[k] W} {R : B →ₗ[k] H}
    (c : Corner D δ ρ d₀ d₁ R)


variable {E G J : Type*} [AddCommGroup E] [AddCommGroup G] [AddCommGroup J]
    (C : Reflected G E J) [CharZero k]

theorem integral_summand {t : B} (ht : R t = 0) (hn : ρ t ∉ δ.range)
    (e : (outQ c).ker →+ E) (r : E →+ (outQ c).ker)
    (he : ∀ x, C.u (e x) = -e x) (hr : ∀ x, r (e x) = x) :
    ∃ (s : V ⧸ D.range →+ G) (p : G →+ V ⧸ D.range),
      Function.LeftInverse p s ∧ Function.Injective s ∧
      (∀ x, C.ch (s x) = e (classSection c ht x)) ∧
      (∀ x, C.s (s x) = -s x) ∧
      (∀ f : G →+ G, (∀ z, f (C.s z) = C.s (f z)) →
        (∀ z, ∀ x, C.ch z = e x → C.ch (f z) = C.ch z) →
        ∀ x, f (s x) = s x) := by
  let a := e.comp (classSection c ht).toAddMonoidHom
  let s := intoIntegral C k a
  obtain ⟨P,hP⟩ := has_retraction c ht hn
  let p := P.toAddMonoidHom.comp (r.comp C.ch)
  have hch : ∀ x, C.ch (s x) = e (classSection c ht x) :=
    fun x => into_character C a (fun y => he _) x
  have hs : Function.LeftInverse p s := by
    intro x
    change P (r (C.ch (s x))) = x
    rw [hch,hr,hP x]
  refine ⟨s,p,hs,hs.injective,hch,into_sign C a,?_⟩
  intro f hf hc x
  apply diff_twist C f hf (a (quarter k _ x))
  intro z hz
  rw [show C.u (a (quarter k _ x)) = -a (quarter k _ x) from he _,
      sub_neg_eq_add] at hz
  apply hc z
    (classSection c ht (quarter k _ x) + classSection c ht (quarter k _ x))
  rw [map_add]
  exact hz

end QuadricRead
