/-! The full collision after translation, including residue characteristic two. -/
namespace TwistFiltration

variable {R I U : Type} [Lean.Grind.Field R]

theorem translated_handle (v w a t e : R) :
    (v-a*e)*(w-t*a)=v*w-a*e*w-t*v*a+t*a^2*e := by grind

theorem link (c d x y : R) (ne : x ≠ y)
    (h : c*(x-y)=d*(x-y)) : c=d := by grind

theorem two_values (q s : U → R) (a b : U) (hne : q a ≠ q b)
    (h : ∀ i j, s i*(q i-q j)=s j*(q i-q j)) :
    ∀ i, s i=s a := by
  have hab := link (s a) (s b) (q a) (q b) hne (h a b)
  intro i
  by_cases hi : q i=q a
  · have hbi := link (s i) (s b) (q i) (q b) (by grind) (h i b)
    exact hbi.trans hab.symm
  · exact link (s i) (s a) (q i) (q a) hi (h i a)

def rescale (c : R) (v : I → R) : I → R := fun k => c*v k

theorem line_eigenvalue
    (D : (I → R) → I → R) (P : U → (I → R) → I → R)
    (v : U → I → R) (L : U → (I → R) → R) (q : U → R)
    (unit : I) (a b : U) (hne : q a ≠ q b)
    (normal : ∀ i, v i unit=1)
    (proj : ∀ i w, P i w=rescale (L i w) (v i))
    (diff : ∀ i j, L j (v i)=q i-q j)
    (hit : ∀ i, ∃ w, L i w=1)
    (comm : ∀ i w, D (P i w)=P i (D w))
    (lin : ∀ c w, D (rescale c w)=rescale c (D w))
    (hom : ∀ i c w, L i (rescale c w)=c * L i w) :
    ∃ s : R, ∀ i, D (v i)=rescale s (v i) := by
  let d := fun i => D (v i) unit
  have eig (i : U) : D (v i)=rescale (d i) (v i) := by
    obtain ⟨w,hw⟩ := hit i
    have id : rescale (1:R) (v i)=v i := by
      funext k
      simp only [rescale]
      grind
    have e := comm i w
    rw [proj,hw,id,proj] at e
    have t := congrFun e unit
    simp only [rescale,normal] at t
    have ds : d i=L i (D w) := by
      unfold d
      grind
    rw [ds]
    exact e
  have step (i j : U) : d i*(q i-q j)=d j*(q i-q j) := by
    have e := comm j (v i)
    rw [proj,proj,lin,eig,eig,hom,diff] at e
    have t := congrFun e unit
    simp only [rescale,normal] at t
    grind
  refine ⟨d a,fun i => ?_⟩
  rw [eig, two_values q d a b hne step i]

theorem scalar_spanning
    (D : (I → R) → I → R) (v : U → I → R) (s : R)
    (eig : ∀ i, D (v i)=rescale s (v i))
    (add : ∀ w z, D (fun i => w i+z i)=fun i => D w i+D z i)
    (lin : ∀ c w, D (rescale c w)=rescale c (D w))
    (span : ∀ prop : (I → R) → Prop, (∀ i, prop (v i)) →
      (∀ w z, prop w → prop z → prop (fun i => w i+z i)) →
      (∀ c w, prop w → prop (rescale c w)) → ∀ w, prop w) :
    ∀ w, D w=rescale s w := by
  apply span (fun w => D w=rescale s w) eig
  · intro w z hw hz
    rw [add, hw,hz]
    funext k
    simp only [rescale]
    grind
  · intro c w hw
    rw [lin,hw]
    funext k
    simp only [rescale]
    grind

end TwistFiltration
