module

public import StructureCompetition.PrefixFamilies.Encoding

/-! PREFIX-CONTACT §3. The finite-list obstruction applies to the closure, with no control on escaping products. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {θ : Parameters} {p : ℝ[X]} {r : ℕ}

theorem encode_target (h : runs θ 2 p) (d : p.natDegree = 24) :
    vector 24 p ∈ algebraicRange (formula θ) := by
  let y := monicAt 24 p
  obtain ⟨mon,deg⟩ := monicAt_row (p := p) d (by decide)
  have scale : C p.leadingCoeff * y = p := by
    have nz : p ≠ 0 := by intro e;simp [e] at d
    rw [show y = monicAt 24 p from rfl,monicAt,←d,coeff_natDegree,←mul_assoc,←map_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr nz),map_one,one_mul]
  obtain ⟨U,pr,hp⟩ := h
  have run : runs θ 2 y := ⟨U,pr,mul_C_mem _ hp⟩
  obtain ⟨M,N,ms,_,_,md,hn,hz,hb⟩ := (elimination θ (by omega) mon).mp run
  have dim : M.natDegree = 12 := by omega
  refine ⟨fill M N (y-(M^2-N^2)) p.leadingCoeff,?_⟩
  funext i
  have eq : M^2-N^2+(y-(M^2-N^2)) = y := by ring
  change MvPolynomial.eval (fill M N (y-(M^2-N^2)) p.leadingCoeff) (formula θ i) = _
  change y-(M^2-N^2) ∈ space θ at hb
  rw [formula_eval ms dim hn hz hb,eq,scale]
  rfl

theorem thin_menu (fin : Θ.Finite) : smallImage (image Θ 2 24) := by
  induction Θ,fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,?_⟩
    rintro _ ⟨_,_,_,⟨_,h,_⟩,_⟩
    exact h.elim
  | @insert θ T _ _ ih =>
    apply ((dependent_range (formula θ) (by decide)).union ih).mono
    rintro _ ⟨p,d,hp,⟨t,ht,run⟩,rfl⟩
    rcases ht with rfl | ht
    · exact Or.inl (encode_target run d)
    exact Or.inr ⟨p,d,hp,⟨t,ht,run⟩,rfl⟩

theorem no_open24 (fin : Θ.Finite) :
    (interior (closure (image Θ 2 24))) = ∅ := by
  by_contra bad
  exact (thin_menu fin).closure.no_open isOpen_interior
    (Set.ne_empty_iff_nonempty.mp bad) interior_subset

theorem finite_two_upper (fin : Θ.Finite) (h : hasOpen Θ 2 r ∨ hasDense Θ 2 r) :
    r ≤ 22 := by
  have piece : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ closure (image Θ 2 r) := by
    rcases h with ho|hd
    · exact ⟨_,isOpen_interior,ho,interior_subset.trans subset_closure⟩
    exact ⟨domain r,domain_open _,domain_nonempty _,hd⟩
  obtain ⟨U,op,ne,sub⟩ := piece
  have someOutput := closure_nonempty_iff.mp (ne.mono sub)
  obtain ⟨_,p,hp,_,run,_⟩ := someOutput
  have ne23 := (forbidden run).2
  obtain ⟨θ,_,hr⟩ := run
  have bound := hr.bound
  by_contra! gt
  have : r = 24 := by omega
  clear hp
  subst r
  exact (thin_menu fin).closure.no_open op ne sub

end
end StructureCompetition.PrefixFamilies
