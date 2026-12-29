module

public import LogRank.MotionTransport

/-! Lifting a pair estimate pays for the orbit index and two copies of the subgroup index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

omit [AddCommGroup G] in
theorem Hit.enlarge (hs : R ⊆ A) (ht : T' ⊆ T)
    (ha : A.card ≤ 2^e*R.card) (hb : T.card ≤ 2^e*T'.card) (h : Hit f R T' d) :
    Hit f A T (e+d) := by
  obtain ⟨R',hr,E,a,hx,hy,hu,hc⟩ := h
  have hh := Nat.mul_le_mul_right (Fintype.card G ^ 2) hb
  rw [mul_assoc] at hh
  exact ⟨R',hr.trans hs,E,a,combine ha hx,combine hh hy,fun p hp => ht (hu p hp),hc⟩

def pairMap (H : AddSubgroup G) (a : Q → G) (p : (Q × H) × H) :=
  (parent H a p.1,shift H (a p.1.1) p.2)

omit [Fintype G] in
theorem pair_injective (H : AddSubgroup G) (a : Q → G) :
    Function.Injective (pairMap H a) := by
  rintro ⟨⟨q,x⟩,y⟩ ⟨⟨q',x'⟩,y'⟩ he
  have h : q = q' := congrArg (fun z => z.1.1) he
  subst q'
  have hx : x=x' := shift_injective H (a q) (congrArg (fun z => z.1.2) he)
  have hy : y=y' := shift_injective H (a q) (congrArg Prod.snd he)
  rw [hx,hy]

theorem Hit.up {a : Q → G} (hu : Hit (along f H a) A T' d)
    (hs : T' ⊆ T) (ht : T.card ≤ 2^r*T'.card) (hi : indexAt H e) :
    Hit f A T (r+2*e+d) := by
  obtain ⟨R,hr,E,s,hx,hy,hv,hc⟩ := hu
  refine ⟨R,hr,E.image (pairMap H a),s,?_,?_,?_,?_⟩
  · exact hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [card_image_of_injective _ (pair_injective H a)]
    unfold indexAt at hi
    rw [← subgroup_count] at hi
    apply combine _ hy
    apply (Nat.mul_le_mul ht (Nat.pow_le_pow_left hi 2)).trans_eq
    rw [mul_pow,← pow_mul,Nat.mul_comm e,pow_add]
    ring
  · intro p hp
    obtain ⟨u,h,rfl⟩ := mem_image.mp hp
    exact hs (hv u h)
  intro x h p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact hc x h u hu

end LogRank.Motion
