import SymmetricLift
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace BitWindows

theorem repeated {J : Type*} (l : List J) (hl : ¬l.Nodup) :
    ∃ a t, l.Perm (a::a::t) := by
  induction l with
  | nil => exact (hl List.nodup_nil).elim
  | cons a l ih =>
    classical
    by_cases ha : a ∈ l
    · exact ⟨a,l.erase a,(List.perm_cons_erase ha).cons a⟩
    obtain ⟨b,t,hp⟩ := ih (fun h => hl (List.nodup_cons.mpr ⟨ha,h⟩))
    exact ⟨b,a::t,(hp.cons a).trans ((List.Perm.swap b a (b::t)).trans
      ((List.Perm.swap b a t).cons b))⟩

variable {W X Y J : Type*} [AddCommGroup W] [AddCommGroup Y]
  {B : Bits W X} {k : ℕ} {v : (X → ℤ) → Y}

namespace Bits

noncomputable def frame (k : ℕ) (B : Bits W X) (v : (X → ℤ) → Y)
    (b : J → W) (s : Finset J) : Y := B.extend k v (s.toList.map b)

theorem basisWords (hk : 1 ≤ k) (h : B.Coherent v k)
    (b : J → W) (P : AddSubgroup Y) (base : ∀ s : Finset J, B.frame k v b s ∈ P)
    (l : List J) : B.extend k v (l.map b) ∈ P := by
  classical
  by_cases q : l.Nodup
  · rw [← symmetric hk h ((List.toFinset_toList q).map b)]
    exact base _
  obtain ⟨a,t,hp⟩ := repeated l q
  rw [symmetric hk h (hp.map b),List.map_cons,List.map_cons,compress hk h]
  exact P.zsmul_mem (basisWords hk h b P base (a::t)) _
termination_by l.length
decreasing_by
  have hl := hp.length_eq
  simp only [List.length_cons] at hl ⊢
  omega

theorem moveLetter (hk : 1 ≤ k) (h : B.Coherent v k) (b : J → W)
    (a : J) (r : List W) (j : List J) :
    B.extend k v (b a :: (r ++ j.map b)) = B.extend k v (r ++ (a::j).map b) := by
  rw [List.map_cons]
  exact symmetric hk h List.perm_middle.symm

theorem normalize (hk : 1 ≤ k) (h : B.Coherent v k)
    (b : J → W) (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum)
    (P : AddSubgroup Y) (base : ∀ s : Finset J, B.frame k v b s ∈ P)
    (l : List W) (j : List J) : B.extend k v (l ++ j.map b) ∈ P := by
  induction l generalizing j with
  | nil => exact basisWords hk h b P base j
  | cons a r ih =>
    obtain ⟨w,rfl⟩ := gen a
    induction w generalizing j with
    | nil =>
      simp only [List.map_nil,List.sum_nil,List.cons_append,zeroValue hk h]
      exact P.zero_mem
    | cons x t inner =>
      have hx := moveLetter hk h b x ((t.map b).sum::r) j
      simp only [List.cons_append] at hx
      rw [List.map_cons,List.sum_cons,List.cons_append,expand h,
        moveLetter hk h b x r j,hx]
      exact P.sub_mem (P.add_mem (ih (x::j)) (inner j)) (P.zsmul_mem (inner (x::j)) _)

theorem normalForm (hk : 1 ≤ k) (h : B.Coherent v k)
    (b : J → W) (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum)
    (P : AddSubgroup Y) (base : ∀ s : Finset J, B.frame k v b s ∈ P)
    (l : List W) : B.extend k v l ∈ P := by
  simpa only [List.map_nil,List.append_nil] using normalize hk h b gen P base l []

end Bits

def words {I : Type*} [Fintype I] (f : I → Y) : AddSubgroup Y where
  carrier := {y | ∃ z : I → ℤ, ∑ i, z i • f i = y}
  zero_mem' := by
    refine ⟨fun _ => 0,?_⟩
    simp
  add_mem' := by
    rintro a b ⟨u,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun i => u i + w i,by simp only [add_zsmul,Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro a ⟨u,rfl⟩
    exact ⟨fun i => -u i,by simp only [neg_zsmul,Finset.sum_neg_distrib]⟩

theorem oneWord {I : Type*} [Fintype I] (f : I → Y) (i : I) : f i ∈ words f := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  simp only [ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']

theorem addWords {I : Type*} (P : AddSubgroup Y) (f : I → Y)
    (hf : ∀ i, f i ∈ P) (s : Finset I) : ∑ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact P.zero_mem
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact P.add_mem (hf i) ih

end BitWindows
