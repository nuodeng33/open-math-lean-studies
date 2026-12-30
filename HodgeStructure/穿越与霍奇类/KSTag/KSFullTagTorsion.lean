import KSFullHeightWitness
import KSFullRank

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Half := {x : Surface // x+x = 0}
abbrev Binary := Fin 2 × Fin 2 × Fin 2 × Fin 2

def halve (p : Pair) := (2:ℂ)⁻¹ • p

theorem double (p : Pair) : halve p + halve p = p := by
  rw [←two_smul ℂ,halve,smul_inv_smul₀ two_ne_zero]

theorem halfInj : Function.Injective halve := by
  intro x y h
  exact (double x).symm.trans (by rw [h,double])

theorem twiceEqual (x y : Pair) (e : x+x = y+y) : x=y := by
  rw [←two_smul ℂ,←two_smul ℂ] at e
  exact smul_right_injective _ (two_ne_zero: (2:ℂ) ≠ 0) e

def point (a : Period) : Half :=
  ⟨quotient (halve (displacement a)),by
    rw [←map_add,double,quotientKernel]
    exact ⟨_,rfl⟩⟩

def binary (a : Period) : Binary :=
  (⟨(a.1.1%2).toNat,by omega⟩,⟨(a.1.2%2).toNat,by omega⟩,
   ⟨(a.2.1%2).toNat,by omega⟩,⟨(a.2.2%2).toNat,by omega⟩)

def representative (u : Binary) : Period :=
  ((u.1.val,u.2.1.val),(u.2.2.1.val,u.2.2.2.val))

theorem reduced (u : Binary) : binary (representative u) = u := by
  rcases u with ⟨i,j,k,l⟩
  simp only [binary,representative]
  ext <;> simp only <;> omega

theorem even (a b : Period) :
    binary a = binary b ↔ ∃ p, p+p = a-b := by
  rcases a with ⟨⟨x,y⟩,z,w⟩
  rcases b with ⟨⟨r,s⟩,t,u⟩
  constructor
  · intro h
    simp [binary,Fin.ext_iff] at h
    refine ⟨(((x-r)/2,(y-s)/2),((z-t)/2,(w-u)/2)),?_⟩
    ext <;> simp <;> omega
  rintro ⟨⟨⟨i,j⟩,k,l⟩,h⟩
  simp at h
  ext <;> simp [binary] <;> omega

theorem same (a b : Period) : point a = point b ↔ binary a = binary b := by
  rw [←Subtype.val_inj]
  change quotient (halve (displacement a)) = quotient (halve (displacement b)) ↔ _
  rw [←sub_eq_zero,←map_sub,quotientKernel,even]
  apply exists_congr
  intro p
  have s : displacement (a-b) = displacement a - displacement b := by
    rw [eq_sub_iff_add_eq,←displace,sub_add_cancel]
  have d := displacementInjective.eq_iff (a:=p+p) (b:=a-b)
  rw [←d,displace,s]
  constructor
  · intro z
    rw [z,sub_add_sub_comm,double,double]
  intro e
  apply twiceEqual
  rw [e,sub_add_sub_comm,double,double]

theorem onto : Function.Surjective point := by
  rintro ⟨y,hy⟩
  obtain ⟨x,h⟩ : ∃ x, quotient x = y := ⟨localZ y y,projects (P.source y)⟩
  rw [←h,←map_add,quotientKernel] at hy
  obtain ⟨a,ha⟩ := hy
  refine ⟨a,Subtype.ext ?_⟩
  change quotient (halve (displacement a)) = y
  rw [ha,twiceEqual (halve (x+x)) x (double _),h]

def coded : Binary ≃ Half := Equiv.ofBijective (point ∘ representative) (by
  constructor
  · intro i j e
    simpa only [reduced] using (same (representative i) (representative j)).mp e
  intro y
  obtain ⟨a,rfl⟩ := onto y
  exact ⟨binary a,(same _ _).mpr (reduced _)⟩)

def halves : Fin 16 ≃ Half := (Fintype.equivFinOfCardEq (α:=Binary)
  (by simp [Binary])).symm.trans coded

def names : Fin 32 ≃ (induce Z).ker := (Fintype.equivFinOfCardEq (α:=Residues)
  (by simp [Residues])).symm.trans KSSeed.labels

def label (a : Fin 32) : Surface := names a

theorem labelInjective : Function.Injective label := fun _ _ e =>
  names.injective (Subtype.ext e)

theorem labelKernel (a : Fin 32) : induce Z (label a) = 0 := (names a).property

theorem labelRange {x : Surface} : induce Z x = 0 ↔ ∃ a, label a = x := by
  constructor
  · intro h
    exact ⟨names.symm ⟨x,h⟩,congrArg Subtype.val (names.apply_symm_apply _)⟩
  rintro ⟨a,rfl⟩
  exact labelKernel _

end
end KSTag