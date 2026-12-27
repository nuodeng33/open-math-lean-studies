module

public import LogRank.Energy
public import LogRank.Basic

/-! An injective real-linear image of the bit cube has at most 6^k
additive collisions. The bound costs no choice of a norm on its image. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset

variable {k : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G]

def bitVector {I : Type} (x : I → Bool) : I → ℝ := fun i => if x i then 1 else 0

theorem bitVector_injective {I : Type} :
    Function.Injective (bitVector (I := I)) := by
  intro x y h
  funext i
  have he := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [bitVector]

private abbrev Quad (B : Type) := (B × B) × (B × B)

private def good : Finset (Quad Bool) :=
  Finset.univ.filter fun b => b.1.1.toNat + b.2.1.toNat = b.1.2.toNat + b.2.2.toNat

private theorem good_card : good.card = 6 := by decide

private def pack (x : Quad (Fin k → Bool)) (i : Fin k) : Quad Bool :=
  ((x.1.1 i,x.1.2 i),x.2.1 i,x.2.2 i)

private theorem pack_injective : Function.Injective (pack (k := k)) := by
  intro x y he
  exact Prod.ext (Prod.ext (funext fun i => congrArg (fun b => b.1.1) (congrFun he i))
    (funext fun i => congrArg (fun b => b.1.2) (congrFun he i)))
    (Prod.ext (funext fun i => congrArg (fun b => b.2.1) (congrFun he i))
      (funext fun i => congrArg (fun b => b.2.2) (congrFun he i)))

private theorem bitVector_sum {v : Quad (Fin k → Bool)}
    (h : bitVector v.1.1 + bitVector v.2.1 = bitVector v.1.2 + bitVector v.2.2)
    (i : Fin k) : pack v i ∈ good := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he := congrFun h i
  simp only [Pi.add_apply,bitVector] at he
  unfold pack
  have t (b : Bool) : (if b then (1 : ℝ) else 0) = b.toNat := by cases b <;> simp
  simp only [t] at he
  exact_mod_cast he

def cubeImage (a : (Fin k → Bool) → G) : Finset G := Finset.univ.image a

theorem cube_energy_bound (a : (Fin k → Bool) → G)
    (ha : ∀ x y x' y', a x + a y = a x' + a y' →
      bitVector x + bitVector y = bitVector x' + bitVector y') :
    (cubeImage a).addEnergy (cubeImage a) ≤ 6 ^ k := by
  let A := cubeImage a
  let Z := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun v => v.1.1 + v.2.1 = v.1.2 + v.2.2)
  have choose_word (z : G) (hz : z ∈ A) : ∃ w, a w = z := by
    obtain ⟨w, _, hw⟩ := mem_image.mp hz
    exact ⟨w, hw⟩
  have decode (z : ↥Z) : ∃ v : Quad (Fin k → Bool),
      ((a v.1.1,a v.1.2),a v.2.1,a v.2.2) = z.val := by
    obtain ⟨⟨⟨x,y⟩,u,v⟩, hz⟩ := z
    simp only [Z,mem_filter,mem_product] at hz
    obtain ⟨xx,hx⟩ := choose_word _ hz.1.1.1
    obtain ⟨yy,hy⟩ := choose_word _ hz.1.1.2
    obtain ⟨uu,hu⟩ := choose_word _ hz.1.2.1
    obtain ⟨vv,hv⟩ := choose_word _ hz.1.2.2
    exact ⟨((xx,yy),uu,vv),by simp [hx,hy,hu,hv]⟩
  choose v hv using decode
  have valid (z : ↥Z) (i : Fin k) : pack (v z) i ∈ good := by
    have he := (mem_filter.mp z.property).2
    rw [← hv z] at he
    exact bitVector_sum (ha _ _ _ _ he) i
  let code (z : ↥Z) (i : Fin k) : ↥good := ⟨_,valid z i⟩
  have hi : Function.Injective code := by
    intro z w he
    have hvw : v z = v w :=
      pack_injective (funext fun i => congrArg Subtype.val (congrFun he i))
    apply Subtype.ext
    rw [← hv z, ← hv w, hvw]
  change Z.card ≤ 6^k
  simpa only [Fintype.card_coe,Fintype.card_fun,good_card,Fintype.card_fin] using
    Fintype.card_le_of_injective code hi

theorem linear_cube_energy (M : Matrix (Fin k) (Fin k) ℝ) (hm : Function.Injective M.mulVec) :
    let A := cubeImage fun w => M.mulVec (bitVector w)
    A.addEnergy A ≤ 6^k := by
  refine cube_energy_bound _ fun x y x' y' he => hm ?_
  simpa only [Matrix.mulVec_add] using he

end LogRank
