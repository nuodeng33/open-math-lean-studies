module

public import RankCompetition.TR05.CubeTangent
public import RankCompetition.TR05.CubeRoom

/-!
The recursive split for arbitrary lists of blocked coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

variable {I : Type} [Fintype I] (a : I → Bool) (x : I → Position d)

def group (b : Bool) := univ.filter fun i => a i = b

@[simp] theorem in_group (b : Bool) (i : I) : i ∈ group a b ↔ a i = b := by
  simp [group]

@[simp] theorem other_group (b : Bool) : (group a b)ᶜ = group a (!b) := by
  ext i; cases b <;> simp

def double (i : I) := stack (a i) (x i)

theorem projection (b : Bool) (w : I → Coeff (d+1)) :
    project b (∑ i, tang (cube (d+1)) (double a x i) (w i)) =
      (∑ i ∈ group a b, tang (cube d) (x i) (short b (w i))) +
      ∑ i ∈ (group a b)ᶜ, (sign b * (w i).2 0) • (cube d).val (x i) := by
  rw [map_sum,← sum_add_sum_compl (group a b)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [double,project_tang,ite_eq_left ((in_group _ _ _).mp hi).symm]
  refine sum_congr rfl fun i hi => ?_
  rw [double,project_tang,ite_eq_right (Ne.symm (mt (in_group _ _ _).mpr (mem_compl.mp hi)))]

theorem split_kernel {l : List ℕ} (hx : ∀ b, Room d (cut b l) (group a b) x)
    (w : I → Coeff (d+1)) (hw : (∑ i, tang (cube (d+1)) (double a x i) (w i)) ∈
      fixed (d+1) l) : w = 0 := by
  have h (b : Bool) := hx b (fun i => short b (w i)) (fun i => sign b * (w i).2 0)
    (by rw [← projection];exact project_fixed b hw)
  ext i : 1
  exact short_zero (a i) ((h (a i)).1 i (by simp)) ((h (!(a i))).2 i (by simp))

theorem divide {l : List ℕ} (a : I → Bool)
    (h : ∀ b, Fits d (cut b l) (group a b).card)
    (hc : ∀ b, (cut b l).length + (group a b).card*(d+1) +
      (group a (!b)).card ≤ 2^d) : Fits (d+1) l (Fintype.card I) := by
  obtain ⟨z,hz⟩ := (General.all (univ : Finset Bool)
    (P:=fun b => Room d (cut b l) (group a b))
    (fun b _ => general_room (h b) (by rw [other_group];exact hc b))).some
  exact number (Fintype.equivFin I) (x:=double a z)
    (split_kernel a z (fun b => hz b (mem_univ b)))

def assignment (m : ℕ) (i : Fin k) := decide (m ≤ i.val)

theorem group_zero {m : ℕ} (hm : m ≤ k) :
    (group (assignment (k:=k) m) false).card = m := by
  let f (i : Fin m) : Fin k := i.castLE hm
  have e : group (assignment (k:=k) m) false = univ.image f := by
    ext i
    simp only [in_group,assignment,decide_eq_false_iff_not,not_le,mem_image,mem_univ,
      true_and]
    constructor
    · intro h; exact ⟨⟨i,h⟩,rfl⟩
    rintro ⟨j,rfl⟩;exact j.isLt
  rw [e,card_image_of_injective _ (by intro i j h;have h' := congrArg Fin.val h;exact Fin.ext h'),
    card_univ,Fintype.card_fin]

theorem divide_at {m : ℕ} {l : List ℕ} (hm : m ≤ k)
    (hh : Fits d (cut false l) m) (ht : Fits d (cut true l) (k-m))
    (hc : (cut false l).length + m*(d+1)+(k-m) ≤ 2^d)
    (hd : (cut true l).length + (k-m)*(d+1)+m ≤ 2^d) :
    Fits (d+1) l k := by
  let a := assignment (k:=k) m
  have he : (group a false).card = m := group_zero hm
  have he' : (group a true).card = k-m := by
    rw [show group a true = (group a false)ᶜ by ext i; simp,
      card_compl,Fintype.card_fin,he]
  rw [← Fintype.card_fin k]
  refine divide a ?_ ?_
  · rintro (_|_)
    · rwa [he]
    rwa [he']
  rintro (_|_)
  · simpa only [he,Bool.not_false,he'] using hc
  simpa only [he',Bool.not_true,he] using hd

end RankCompetition.TR05.Binary
