import KSFullUniformLocal

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

def proj (j : J) : R J →+* KSGerm.R where
  toFun u := ⟨Germ.map (fun x => x j) u.val,by
    obtain ⟨f,h,rfl⟩ := presents u
    exact ⟨_,h.one j,rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro u v
    obtain ⟨_,_,rfl⟩ := presents u
    obtain ⟨_,_,rfl⟩ := presents v
    rfl
  map_mul' := by
    intro u v
    obtain ⟨_,_,rfl⟩ := presents u
    obtain ⟨_,_,rfl⟩ := presents v
    rfl

def diag (J : Type) : KSGerm.R →+* R J where
  toFun u := ⟨Germ.map (fun x (_ : J) => x) u.val,by
    obtain ⟨f,h,rfl⟩ := KSGerm.presents u
    exact ⟨_,along h,rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro u v
    obtain ⟨_,_,rfl⟩ := KSGerm.presents u
    obtain ⟨_,_,rfl⟩ := KSGerm.presents v
    rfl
  map_mul' := by
    intro u v
    obtain ⟨_,_,rfl⟩ := KSGerm.presents u
    obtain ⟨_,_,rfl⟩ := KSGerm.presents v
    rfl

theorem evaluate (j : J) {f : V → J → ℂ} (h : uniform f) :
    proj j (mk h) = KSGerm.mk (h.one j) := rfl

theorem stable (j : J) (u : KSGerm.R) : proj j (diag J u) = u := by
  obtain ⟨_,_,rfl⟩ := KSGerm.presents u
  rfl

open scoped Classical

def indicator (s : Set J) (j : J) : ℂ := if j ∈ s then 1 else 0
def e (s : Set J) := mk (constant (indicator s))

theorem prod (s t : Set J) : e s * e t = e (s ∩ t) := by
  apply (equal (h:=(constant (indicator s)).mul (constant (indicator t))) (k:=constant _)).mpr
  apply Eventually.of_forall
  intro z
  funext j
  by_cases h : j ∈ s <;> simp [indicator,h]

theorem idem (s : Set J) : e s * e s = e s := by rw [prod,Set.inter_self]

theorem unit : e (Set.univ : Set J) = 1 := by
  apply (equal (h:=constant (indicator Set.univ)) (k:=constant (1:J → ℂ))).mpr
  exact Eventually.of_forall fun _ => funext fun i => by simp [indicator]

theorem empty : e (∅ : Set J) = 0 := by
  apply (equal (h:=constant (indicator ∅)) (k:=constant (0:J → ℂ))).mpr
  exact Eventually.of_forall fun _ => funext fun i => by simp [indicator]

theorem sub {s t : Set J} (h : s ⊆ t) : e t * e s = e s := by
  rw [prod,Set.inter_eq_self_of_subset_right h]

end
end KSUniform