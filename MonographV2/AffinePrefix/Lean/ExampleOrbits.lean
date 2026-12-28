import PaperAffineTable
namespace StructureCompetition.PrefixFamilies
open Set
noncomputable section

/-- Original (u,v,w) coordinates as a product with its ordinary Euclidean topology. -/
def coordinates (θ : Parameters) : ℝ × (ℝ × ℝ) := (θ.u,θ.v,θ.w)
def exOrbit (e : ℝ) : Set (ℝ×(ℝ×ℝ)) :=
 {T | ∃ a q : ℝ, a≠0 ∧ coordinates (transformed ⟨0,e,0⟩ a q)=T}
def exDomain (e : ℝ) : Set (ℝ×ℝ) :=
 {z | 0<e*(z.2+5*z.1^2/8)}
def exGraph (u v : ℝ) := -3*u*v/2-5*u^3/8
private lemma ex_image (e a q : ℝ) :
 coordinates (transformed ⟨0,e,0⟩ a q)=
 (-4*q,(a^2*e-10*q^2,exGraph (-4*q) (a^2*e-10*q^2))) := by
 unfold coordinates transformed depressedA depressedB exGraph
 simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero,
   mul_zero,zero_mul]
 congr 2
 ring
private lemma ex_classify (e : ℝ) (hee : e^2=1) (u v w : ℝ) :
 (u,v,w)∈exOrbit e ↔ (u,v)∈exDomain e ∧ w=exGraph u v := by
 constructor
 · rintro ⟨a,q,ha,E⟩
   rw [ex_image] at E
   rcases Prod.mk.inj E with ⟨rfl,E2⟩
   rcases Prod.mk.inj E2 with ⟨rfl,rfl⟩
   refine ⟨?_,rfl⟩
   change 0<e*(a^2*e-10*q^2+5*(-4*q)^2/8)
   rw [show e*(a^2*e-10*q^2+5*(-4*q)^2/8)=a^2*e^2 by ring,hee,mul_one]
   exact sq_pos_of_ne_zero ha
 · rintro ⟨s,rfl⟩
   change 0<e*(v+5*u^2/8) at s
   let a:=Real.sqrt (e*(v+5*u^2/8))
   have h := Real.sq_sqrt s.le
   change a^2=_ at h
   have V : a^2*e-10*(-u/4)^2=v := by
     rw [h]
     linear_combination (v+5*u^2/8)*hee
   refine ⟨a,-u/4,(Real.sqrt_pos.mpr s).ne',?_⟩
   rw [ex_image,V,show -4*(-u/4)=u by ring]
theorem two_example_charts (e : ℝ) (h : e^2=1) :
 IsOpen (exDomain e) ∧ (exDomain e).Nonempty ∧ Nonempty (exOrbit e ≃ₜ exDomain e) := by
 refine ⟨isOpen_lt continuous_const (by change Continuous (fun p : ℝ×ℝ=>e*(p.2+5*p.1^2/8));fun_prop),?_,?_⟩
 · refine ⟨(0,e),?_⟩
   change 0<e*(e+5*(0:ℝ)^2/8)
   nlinarith
 · refine ⟨{ toFun := fun T=>⟨(T.1.1,T.1.2.1),((ex_classify e h _ _ _).mp T.2).1⟩,
             invFun := fun p=>⟨(p.1.1,p.1.2,exGraph p.1.1 p.1.2),(ex_classify e h _ _ _).mpr ⟨p.2,rfl⟩⟩,
             left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
   · intro T
     apply Subtype.ext
     obtain ⟨⟨u,v,w⟩,hz⟩:=T
     obtain ⟨_,E⟩:=(ex_classify e h _ _ _).mp hz
     exact congrArg (fun t:ℝ=>(u,v,t)) E.symm
   · intro p;exact Subtype.ext rfl
   · fun_prop
   · unfold exGraph;fun_prop
#print axioms two_example_charts
end
end StructureCompetition.PrefixFamilies
