module

public import StructureCompetition.Triangulation.Separated

/-! Two distributions at one pivot are determined by the base and the height. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {h : Level V T n} {z w : V × T → ℝ} {i j : Fin (n+1)} {p : ℕ}

def prior (h : Level V T n) (i j : Fin (n+1)) (p : ℕ) (v : V) :=
  if label v < p then h.key j v else h.key i v

omit [Fintype T] in
lemma Cell.unique (a : Cell h i j p z) {v : V} (hm : label v ≠ p)
    {t : T} (ht : 0 < z (v,t)) : t = prior h i j p v := by
  rcases a v t ht with ⟨rfl,l⟩|⟨rfl,l⟩
  · simp [prior,not_lt.mpr l]
  simp [prior,lt_of_le_of_ne l hm]

lemma Cell.residue (a : Cell h i j p z) (hz : normalized z) {v : V} (hv : label v = p) :
    total h z - weight (h.value ∘ prior h i j p) (base z) =
      z (v,h.key j v) * (level h j v - level h i v) := by
  rw [← over_base,total,weight,weight,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (v,h.key j v) (Finset.mem_univ _)]
  · simp only [Function.comp_apply,prior,hv,lt_self_iff_false,ite_false,level,mul_sub]
  rintro ⟨u,t⟩ _ ne
  rcases (hz.1 (u,t)).eq_or_lt with e|lt
  · simp [← e]
  have key : t = prior h i j p u := by
    by_cases eq : label u = p
    · have e : u = v := label_injective (eq.trans hv.symm)
      subst u
      rcases a v t lt with ⟨rfl,_⟩|⟨rfl,_⟩
      · simp [prior,hv]
      exact (ne rfl).elim
    exact a.unique eq lt
  simp only [Function.comp_apply,key,sub_self]

lemma Cell.same (a : Cell h i j p z) (b : Cell h i j p w)
    (hz : normalized z) (hw : normalized w) (e : base z = base w)
    (u : total h z = total h w) : z = w := by
  funext ⟨v,t⟩
  by_cases hm : label v = p
  · have ez (q : V × T → ℝ) (hq : normalized q) (c : Cell h i j p q)
        (ne : h.key i v ≠ h.key j v) :
        q (v,t) = (if t = h.key i v then base q v - q (v,h.key j v) else 0) +
          (if t = h.key j v then q (v,h.key j v) else 0) := by
      have zero (s : T) (h₁ : s ≠ h.key i v) (h₂ : s ≠ h.key j v) : q (v,s) = 0 := by
        refine le_antisymm (not_lt.mp fun hp => ?_) (hq.1 _)
        exact (c v s hp).elim (fun k => h₁ k.1) (fun k => h₂ k.1)
      have eq : base q v = q (v,h.key i v) + q (v,h.key j v) := by
        unfold base
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (h.key i v))]
        rw [Finset.sum_eq_single_of_mem (h.key j v) (by simp [ne.symm])]
        exact fun x hx hn => zero x (Finset.mem_erase.mp hx).1 hn
      by_cases h₁ : t = h.key i v
      · simp [h₁,ne,eq]
      by_cases h₂ : t = h.key j v
      · simp [h₂,ne.symm]
      simp [h₁,h₂,zero _ h₁ h₂]
    by_cases ne : h.key i v = h.key j v
    · have same (q : V × T → ℝ) (c : Cell h i j p q) : ∀ a, 0 < q (v,a) → a = h.key i v :=
        fun a hq => (c v a hq).elim (fun k => k.1) (fun k => k.1.trans ne.symm)
      rw [single_mass hz (same z a),single_mass hw (same w b),e]
    have d := a.residue hz hm
    rw [u,e,b.residue hw hm] at d
    have val := mul_right_cancel₀ (sub_ne_zero.mpr (h.faithful.ne (Ne.symm ne))) d
    rw [ez z hz a ne,ez w hw b ne,e,val]
  rw [single_mass hz (fun _ => a.unique hm),single_mass hw (fun _ => b.unique hm),e]

end Prism

end
end StructureCompetition.Triangulation
