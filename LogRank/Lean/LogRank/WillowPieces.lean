module

public import LogRank.WillowReady
public import LogRank.WillowAffordable
public import LogRank.CanopyEasyRestrictions

/-! Recover rectangles on injective restrictions of this table, including repeated inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

private theorem mono_unit (w : Bool) (hf : ∀ i j, f i j = w) :
    SignTest.Separates f 1 := by
  refine ⟨fun _ _ => Positive.sign w,?_,?_⟩
  · refine ⟨Unit,inferInstance,fun _ _ => Positive.sign w,fun _ _ => 1,?_,?_,?_⟩
    · intro i
      cases w <;> simp [Positive.sign,SignTest.Ball]
    · intro j
      simp [SignTest.Ball]
    funext i j
    simp [SignTest.gramPair]
  intro i j
  cases w <;> simp [hf,Positive.sign]

private theorem restore [Fintype I] (e : I ↪ X) {U : Finset X}
    (h : U ⊆ univ.map e) (S : Finset ↥U) :
    ∃ P : Finset I, P.card = S.card ∧ ∀ i ∈ P, ∃ z ∈ S, e i = z.val := by
  have hr (z : ↥U) : ∃ i : I, e i = z.val := by
    obtain ⟨i,_,hi⟩ := mem_map.mp (h z.property)
    exact ⟨i,hi⟩
  choose v hv using hr
  let u : ↥U ↪ I := ⟨v,fun z z' he =>
    Subtype.ext ((hv z).symm.trans ((congrArg e he).trans (hv z')))⟩
  refine ⟨S.map u,card_map _,?_⟩
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
  exact ⟨z,hz,hv z⟩

variable [Fintype Y]

private theorem area {i j l m : ℕ}
    (h : i ≤ 2*j) (h' : j ≤ 2^l*m) : i ≤ 2^(l+1)*m := by
  rw [pow_succ',mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ h')

theorem every (h : Plan n p s B k L c) (hwid : Span n B L W)
    (hi : Grade.RillCap.Inverse n) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^W)
    (hp : Affordable f A) (hA : |A| ≤ (B:ℝ)^(RillRun.first n p)) :
    CanopyEasy.Every f 1 ((B^(energy n+42)+1)+(B^(energy n+42)+1)) := by
  intro I J _ _ _ _ l g
  obtain ⟨U,hU,V,hV,hu,hv,ht⟩ :=
    hp (univ.map l) (univ.map g) univ_nonempty.map univ_nonempty.map
  rw [card_map,card_univ] at hu hv
  have h₁ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have h₂ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  let _ := h₁.to_subtype
  let _ := h₂.to_subtype
  let F (x : ↥U) (y : ↥V) := f x.val y.val
  have hF : (commMatrix F).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) (Subtype.val : ↥U → X)
      (Subtype.val : ↥V → Y)).trans hf
  obtain ⟨S,T,w,hS,hT,he⟩ := (ready h hwid hi hF hr ht hA).rectangle hF
  rw [Fintype.card_coe] at hS hT
  obtain ⟨P,heP,hP⟩ := restore l hU S
  obtain ⟨Q,heQ,hQ⟩ := restore g hV T
  refine ⟨P,Q,?_,mono_unit w ?_⟩
  · rw [heP,heQ,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul (area hu hS) (area hv hT)
  intro i j
  obtain ⟨x,hx,he₁⟩ := hP i i.2
  obtain ⟨y,hy,he₂⟩ := hQ j j.2
  change f (l i) (g j) = w
  rw [he₁,he₂]
  exact he x hx y hy

end LogRank.Willow
