module

public import LogRank.MotionRecursion

/-! From many pairs, select two public shifts that work for a large fraction of any prescribed inputs. -/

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

def code (z : Q → G) (p : (Q × G) × G) := (p.1.2,z p.1.1+p.2)

omit [Fintype G] in
theorem recover (hG : Spread.Binary G) {z : Q → G} {p : (Q × G) × G} {a t : G}
    (hp : code z p = (a,t)) : p = ((p.1.1,a),t+z p.1.1) := by
  obtain ⟨⟨i,y⟩,w⟩ := p
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  simp only [add_comm (z i) w,add_assoc,hG (z i),add_zero]

theorem Hit.sample [Fintype Q] (hG : Spread.Binary G) (h : Hit f A T d) (z : Q → G) :
    ∃ R ⊆ A, ∃ V ⊆ T, ∃ (a t : G) (s : Bool),
      A.card ≤ 2^d*R.card ∧ T.card ≤ 2^d*V.card ∧
      ∀ x ∈ R, ∀ q ∈ V, (f x (q,a) ^^ f x (q,t+z q)) = s := by
  obtain ⟨R,hr,E,s,hx,hy,hq,hc⟩ := h
  obtain ⟨⟨a,t⟩,hm⟩ := largest (fun p : E => code z p)
  rw [Fintype.card_coe,Fintype.card_prod,← sq] at hm
  let D := univ.filter fun p : E => code z p = (a,t)
  let q := fun p : E => p.val.1.1
  have hd (p : E) (hp : p ∈ D) : p.val = ((q p,a),t+z (q p)) :=
    recover hG (mem_filter.mp hp).2
  have hi : Set.InjOn q D := by
    intro p hp u hu he
    exact Subtype.ext ((hd p hp).trans (by rw [he];exact (hd u hu).symm))
  refine ⟨R,hr,D.image q,?_,a,t,s,hx,?_,?_⟩
  · intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact hq _ p.property
  · rw [card_image_of_injOn hi]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < Fintype.card G ^ 2)
    exact (hy.trans (Nat.mul_le_mul_left _ hm)).trans_eq
      (by change 2^d * (Fintype.card G ^ 2 * D.card) = _;ring)
  intro x hx i hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  have hh := hc x hx _ p.property
  rw [hd p hp] at hh
  exact hh

theorem full [Nonempty I] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X]
    (hG : Spread.Binary G) (hχ : Signs χ) (hf : Vertical f c) (hp : 0 < L)
    (hr : size f univ univ < 2^L) :
    Hit f univ univ (stagesCost L c) := by
  have hw : Bundle (univ : Finset (Q × G)) univ 0 := by
    refine ⟨fun _ _ => mem_univ _,fun a _ => ?_⟩
    rw [show over (univ : Finset (Q × G)) a = univ by ext; simp,pow_zero,one_mul,card_univ]
  exact recurse hp (steps L c) le_rfl hG hχ univ_nonempty univ_nonempty hw hf hr
    (iterations hr) (by rw [zero_add]; exact le_rfl)

end LogRank.Motion
