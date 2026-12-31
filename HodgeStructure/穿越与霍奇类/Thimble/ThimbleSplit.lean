import ThimbleJacobi

noncomputable section
namespace Thimble


variable {E P V W J C : Type*} [AddCommGroup E] [AddCommGroup P]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup J] [AddCommGroup C]


variable (D : Period E P V W J) (B : Comparison D C)

theorem same_kernel : B.AJ.ker = B.decoded.ker := by
  ext c
  have h := same_reads D B c 0
  simpa using h

theorem image_identity (onto : Function.Surjective B.decoded) :
    B.AJ.range = D.normal.range := by
  ext y
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨B.decoded c,(absolute_read D B c).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨c,rfl⟩ := onto z
    exact ⟨c,absolute_read D B c⟩

def inImage (S : P →+ C) : P →+ B.AJ.range :=
  B.AJ.rangeRestrict.comp S

theorem image_equiv (S : P →+ C) (rep : ∀ a, B.decoded (S a) = a) :
    Function.Bijective (inImage D B S) := by
  constructor
  · intro a b h
    have hh : B.AJ (S a) = B.AJ (S b) := congrArg Subtype.val h
    simpa only [rep] using (same_reads D B _ _).mp hh
  · rintro ⟨_,c,rfl⟩
    exact ⟨B.decoded c,Subtype.ext ((same_reads D B _ _).mpr (rep _))⟩

theorem split_unique (S : P →+ C) (rep : ∀ a, B.decoded (S a) = a)
    (x : C) : ∃! a, x - S a ∈ B.AJ.ker := by
  have h : ∀ a, x - S a ∈ B.AJ.ker ↔ B.decoded x = a := by
    intro a
    rw [same_kernel,AddMonoidHom.mem_ker,map_sub,rep,sub_eq_zero]
  exact ⟨B.decoded x,(h _).mpr rfl,fun _ hu => ((h _).mp hu).symm⟩

theorem keeps_order (S : P →+ C) (rep : ∀ a, B.decoded (S a) = a) (z : P) (k : ℕ) :
    k • B.AJ (S z) = 0 ↔ k • z = 0 := by
  rw [exact_orders D B,rep]

theorem exact_criterion (S : P →+ C) (rep : ∀ a, B.decoded (S a) = a) :
    Function.Bijective (inImage D B S) ∧
    B.AJ.range = D.normal.range ∧
    (∀ x : C, ∃! a, x - S a ∈ B.AJ.ker) ∧
    (∀ z : P, ∀ k : ℕ, k • B.AJ (S z) = 0 ↔ k • z = 0) :=
  ⟨image_equiv D B S rep,image_identity D B fun z => ⟨S z,rep z⟩,
    split_unique D B S rep,keeps_order D B S rep⟩

end Thimble
