import KSFinalGapBound

namespace KSFinal
noncomputable section
namespace Gap
open Forms


variable {X I : Type} [AddCommGroup X] [Module ℚ X] [Fintype I] [DecidableEq I]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (G : Energy ℚ X) (T : I → Module.End ℚ X)

def labels (s : Finset I) (x : X) := ∀ i, T i x=if i∈s then -x else x

variable (hs : ∀ i x, T i (T i x)=x) (ht : ∀ i k x, T i (T k x)=T k (T i x))
   (hg : ∀ i x y, G.B (T i x) (T i y)=G.B x y)
   (S : Module.End ℚ X)
   (he : ∀ s, ∃ c : ℚ, c*c*c=256*c ∧ ∀ x, labels T s x → S x=c • x)

include hg in
omit [Fintype I] in
theorem different (s t : Finset I) (h : s≠t) (x y : X)
    (hx : labels T s x) (hy : labels T t y) : G.B x y=0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  have hz := hg i x y
  rw [hx,hy] at hz
  by_cases hi' : i∈s
  · have ht' : i∉t := fun h' => hi ⟨fun _ => h',fun _ => hi'⟩
    rw [ite_eq_left hi',ite_eq_right ht',map_neg,LinearMap.neg_apply] at hz
    linarith
  have ht' : i∈t := Classical.byContradiction fun h' =>
    hi ⟨fun h'' => (hi' h'').elim,fun h'' => (h' h'').elim⟩
  rw [ite_eq_left ht',ite_eq_right hi',map_neg] at hz
  linarith

include hs ht hg he

theorem against_sign (s : Finset I) (x : X) (hx : labels T s x) (y : X) :
    G.B x (S y)=G.B (S x) y := by
  have hh : ∀ z, z∈LinearMap.ker ((G.B x).comp S - G.B (S x)) := by
    apply signs_span T hs ht
    intro t z hz
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply]
    obtain ⟨c,_,hc⟩ := he s
    by_cases h : s=t
    · subst t
      rw [hc _ hx,hc _ hz,map_smul,map_smul,LinearMap.smul_apply]
    obtain ⟨b,_,hb⟩ := he t
    rw [hc _ hx,hb _ hz,map_smul,map_smul,LinearMap.smul_apply,
      different G T hg s t h _ _ hx hz,smul_zero,smul_zero]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh y))

theorem selfadj (x y : X) : G.B (S x) y=G.B x (S y) := by
  have hh : ∀ z, z∈LinearMap.ker ((G.B y).comp S - G.B (S y)) := by
    apply signs_span T hs ht
    intro s z hz
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply,
      G.symm y (S z),G.symm (S y) z]
    exact (against_sign G T hs ht hg S he s z hz y).symm
  rw [G.symm (S x) y,G.symm x (S y)]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh x))

omit hg in
theorem cubic (x : X) : S (S (S x))=(256:ℚ) • S x := by
  have hh : ∀ z, z∈LinearMap.ker (S*S*S-(256:ℚ) • S) := by
    apply signs_span T hs ht
    intro s z hz
    obtain ⟨c,hc,hh⟩ := he s
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change S (S (S z))=(256:ℚ) • S z
    simp only [hh z hz,map_smul,smul_smul,hc]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh x))

theorem spectral (x : X) : G.B x (S x) ≤16*G.sq x :=
  upper G S (selfadj G T hs ht hg S he) (cubic T hs ht S he) x

end Gap
end
end KSFinal
