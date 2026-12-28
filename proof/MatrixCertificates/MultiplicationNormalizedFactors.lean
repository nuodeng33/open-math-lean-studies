module

public import MatrixCertificates.MultiplicationScaling
public import MatrixCertificates.MultiplicationPivotCount

@[expose] public section

/-! A normalization which preserves every available polynomial. Generators are
stored newest first, with the free scalar generator kept implicit. -/
namespace MultiplicationBudget.Normal
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def spanList : List K[X] → Space K
  | [] => Submodule.span K {1}
  | b::bs => spanList bs ⊔ Submodule.span K {b}

def linearPart {A : Type*} [CommRing A] : List A[X] → List A → A[X]
  | b::bs, c::cs => c • b + linearPart bs cs
  | _, _ => 0

def factor {A : Type*} [CommRing A] (bs : List A[X]) (i : ℕ) (cs : List A) : A[X] :=
  match bs.drop (bs.length-i) with
  | [] => 1
  | b::tail => b + linearPart tail cs

theorem tail_le (b : K[X]) (bs : List K[X]) : spanList bs ≤ spanList (b::bs) := le_sup_left

theorem head_mem (b : K[X]) (bs : List K[X]) : b ∈ spanList (b::bs) :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem one_mem (bs : List K[X]) : (1:K[X]) ∈ spanList bs := by
  induction bs with
  | nil => exact Submodule.subset_span (Set.mem_singleton _)
  | cons b bs ih => exact tail_le b bs ih

theorem c_mem (bs : List K[X]) (a : K) : C a ∈ spanList bs := by
  convert (spanList bs).smul_mem a (one_mem bs) using 1
  simp [smul_eq_C_mul]

private theorem split_sup {V : Space K} {b p : K[X]}
    (hp : p ∈ V ⊔ Submodule.span K {b}) :
    ∃ q ∈ V, ∃ c : K, p = c • b + q := by
  obtain ⟨q,hq,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨q,hq,c,add_comm ..⟩

theorem repr_linear {bs : List K[X]} {p : K[X]} (h : p ∈ spanList bs) :
    ∃ a : K, ∃ cs : List K, cs.length=bs.length ∧ p=C a+linearPart bs cs := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c,[],rfl,by simp [smul_eq_C_mul,linearPart]⟩
  | cons b bs ih =>
    obtain ⟨q,hq,c,rfl⟩ := split_sup h
    obtain ⟨a,cs,hl,he⟩ := ih hq
    exact ⟨a,c::cs,by simp [hl],by simp only [linearPart,he]; abel⟩

theorem linearPart_mem (bs : List K[X]) (v : List K) : linearPart bs v ∈ spanList bs := by
  induction bs generalizing v with
  | nil => cases v <;> exact Submodule.zero_mem _
  | cons b bs ih =>
    cases v with
    | nil => exact Submodule.zero_mem _
    | cons c cs =>
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (head_mem b bs)) (tail_le _ _ (ih cs))

theorem factor_top {A : Type*} [CommRing A] (b : A[X]) (bs : List A[X]) (cs : List A) :
    factor (b::bs) (bs.length+1) cs = b+linearPart bs cs := by
  simp [factor]

theorem factor_tail {A : Type*} [CommRing A] (b : A[X]) (bs : List A[X])
    {i : ℕ} (hi : i≤bs.length) (cs : List A) :
    factor (b::bs) i cs = factor bs i cs := by
  unfold factor
  have h : (b::bs).length-i=(bs.length-i)+1 := by simp; omega
  rw [h,List.drop_succ_cons]

theorem factor_mem (bs : List K[X]) (i : ℕ) (hi : i ≤ bs.length) (cs : List K) :
    factor bs i cs ∈ spanList bs := by
  induction bs with
  | nil => simpa [factor] using one_mem ([] : List K[X])
  | cons b bs ih =>
    by_cases eq : i=bs.length+1
    · subst i
      rw [factor_top]
      exact Submodule.add_mem _ (head_mem b bs) (tail_le b bs (linearPart_mem bs cs))
    · have h : i≤bs.length := by simp at hi; omega
      rw [factor_tail _ _ h]
      exact tail_le _ _ (ih h)

/-- After removing a scalar and pulling out a nonzero leading factor,
at most i−1 free scalars remain. This construction permits redundant
generators and the identically-zero factor. -/
theorem repr_factor {bs : List K[X]} {p : K[X]} (h : p ∈ spanList bs) :
    ∃ i ≤ bs.length, ∃ a c : K, ∃ v : List K,
      v.length=i-1 ∧ p=C a+c • factor bs i v := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨0,le_rfl,c,0,[],rfl,by simp [smul_eq_C_mul]⟩
  | cons b bs ih =>
    obtain ⟨q,hq,c,he⟩ := split_sup h
    by_cases hc : c=0
    · subst c
      simp only [zero_smul, zero_add] at he
      obtain ⟨i,hi,a,c,v,hl,hv⟩ := ih hq
      exact ⟨i,by simp; omega,a,c,v,hl,by rw [factor_tail _ _ hi,he,hv]⟩
    · obtain ⟨a,v,hl,hv⟩ := repr_linear ((spanList bs).smul_mem c⁻¹ hq)
      have e := congrArg (fun z : K[X]=>c • z) hv
      simp [smul_smul,hc,smul_add] at e
      refine ⟨bs.length+1,le_rfl,c*a,c,v,by simpa using hl,?_⟩
      rw [factor_top,he,e,smul_add,map_mul]
      simp only [smul_eq_C_mul]
      ring

theorem include_product {bs : List K[X]} {u v : K[X]} {i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (a b c d : K) (xs ys : List K)
    (hu : u=C a+b • factor bs i xs) (hv : v=C c+d • factor bs j ys) :
    spanList bs ⊔ Submodule.span K {u*v} ≤
      spanList (factor bs i xs*factor bs j ys :: bs) := by
  let w := factor bs i xs*factor bs j ys
  refine sup_le (tail_le w bs) (Submodule.span_le.mpr ?_)
  rintro _ (rfl : _=u*v)
  let S := spanList (w::bs)
  have h1 : C (a*c) ∈ S := c_mem _ _
  have h2 : (a*d) • factor bs j ys ∈ S := S.smul_mem _ (tail_le w bs (factor_mem bs j hj ys))
  have h3 : (b*c) • factor bs i xs ∈ S := S.smul_mem _ (tail_le w bs (factor_mem bs i hi xs))
  have h4 : (b*d) • w ∈ S := S.smul_mem _ (head_mem w bs)
  change u * v ∈ S
  convert S.add_mem (S.add_mem (S.add_mem h1 h2) h3) h4 using 1
  dsimp [w]
  rw [hu,hv]
  simp only [smul_eq_C_mul,map_mul]
  ring

theorem inputs_le : inputs K ≤ spanList ([Polynomial.X] : List K[X]) := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | h
  · exact one_mem _
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact head_mem Polynomial.X []

end
end MultiplicationBudget.Normal
