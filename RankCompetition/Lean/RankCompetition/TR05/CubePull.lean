module

public import RankCompetition.TR05.Sections
public import RankCompetition.TR05.Cube

/-!
Transfer a computation on all binary masks to the original
product chart by selecting one angular coordinate in each mode.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open Block
variable {K Q I : Type}

theorem representatives {n : Fin d → ℕ} (p : Full n) (hd : 0 < d) (hn : ∀ i, 2 ≤ n i) :
    ∃ τ : Coord p univ → Fin d, ∀ c, ∃ e : Fin d ↪ Coord p univ,
      (∀ j, τ (e j) = j) ∧ e (τ c) = c ∧
      ∀ s : Finset (Fin d), ∃ q, (chart p univ).mask q = s.map e := by
  have get (i : Fin d) : ∃ v : Coord p univ, v.1.val = i := by
    obtain ⟨k,_,hk⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (n i))).card by simpa using (show 1 < n i from hn i)) (p i)
    exact ⟨⟨⟨i,mem_univ _⟩,⟨k,hk⟩⟩,rfl⟩
  choose g hg using get
  have hi : Function.Injective g := by
    intro i j h
    exact (hg i).symm.trans ((congrArg (fun v : Coord p univ => v.1.val) h).trans (hg j))
  obtain ⟨τ,ht⟩ := Radix.sections id hd (fun v : Coord p univ => v.1.val) g hi
    (fun i j h => (hg i).symm.trans (h.trans (hg j)))
  refine ⟨τ,?_⟩
  intro c
  obtain ⟨e,he,hc,hm⟩ := ht c
  refine ⟨e,he,hc,?_⟩
  intro s
  apply Radix.cell
  intro i hi j hj h
  obtain ⟨u,_,rfl⟩ := mem_map.mp hi
  obtain ⟨v,_,rfl⟩ := mem_map.mp hj
  exact congrArg e (hm u v (congrArg Subtype.val h))

variable {J : Type} (e : J ↪ K)

theorem der_map (x y : K → ℝ) (s : Finset J) :
    Chart.d (s.map e) x y = Chart.d s (x ∘ e) (y ∘ e) := by
  simp only [Chart.d,sum_map,Chart.m,← map_erase,prod_map,Function.comp_apply]

theorem polar_map (x y z : K → ℝ) (s : Finset J) :
    Chart.dd (s.map e) x y z = Chart.dd s (x ∘ e) (y ∘ e) (z ∘ e) := by
  simp only [Chart.dd,sum_map,← map_erase,der_map,Function.comp_apply]

theorem restrict (e : Fin d ↪ K) {C : Chart K Q} {H : Labels I} {y z : I → K → ℝ} {t : I → ℝ}
    (hm : ∀ s : Finset (Fin d), ∃ q, C.mask q = s.map e) (h : Radix.Data C H y z t) :
    Radix.Data (cube d) H (fun i => y i ∘ e) (fun i => z i ∘ e) t := by
  intro s
  obtain ⟨q,hq⟩ := hm s
  have he (x : K → ℝ) : C.val x q = (cube d).val (x ∘ e) s := by
    simp only [Chart.val,hq,Chart.m,prod_map,cube,id_eq,Function.comp_apply]
  have hd (x v : K → ℝ) : C.der x v q = (cube d).der (x ∘ e) (v ∘ e) s := by
    rw [Chart.der_apply,hq,der_map];rfl
  have hp (x u v : K → ℝ) : C.hess x u v q =
      (cube d).hess (x ∘ e) (u ∘ e) (v ∘ e) s := by
    rw [Chart.hess,hq,polar_map];rfl
  simpa only [Chart.head,Chart.coeff,Pi.add_apply,Pi.smul_apply,he,hd,hp] using h q

end RankCompetition.TR05.Binary
