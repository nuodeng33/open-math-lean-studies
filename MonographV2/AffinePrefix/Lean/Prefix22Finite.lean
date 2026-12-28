import Prefix22OpenMiss
import Prefix22Scale
import PrefixTwentyDensity
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies
namespace MF25.Prefix22

theorem no_dense_of_shrink {Θ : Set Parameters}
    (shrink : ∀ B : Set V3, IsOpen B → 0∈B →
      ∃ a : ℝ, a≠0 ∧ ∀ θ∈Θ, coords (twist a θ) ∈ B) : ¬hasDense Θ 2 22 := by
  intro hd
  obtain ⟨U,uo,⟨x,hx⟩,us,B,bo,b₀,miss⟩:=small_menu_miss
  obtain ⟨a,ha,inc⟩:=shrink B bo b₀
  have h := (scale_dense ha hd) (us hx)
  obtain ⟨y,hy,mem⟩ := (mem_closure_iff.mp h) U uo hx
  obtain ⟨p,d,nz,⟨_,⟨θ,hθ,rfl⟩,pr⟩,eq⟩:=mem
  exact miss y hy _ (inc θ hθ) ⟨p,d,nz,⟨_,rfl,pr⟩,eq⟩

theorem finite_not_dense {Θ : Set Parameters} (fin : Θ.Finite) : ¬hasDense Θ 2 22 := by
  apply no_dense_of_shrink
  intro B bo b₀
  let V (θ : Parameters) : Set ℝ := {a | coords (twist a θ) ∈ B}
  have vo (θ : Parameters) : IsOpen (V θ) := by
    apply bo.preimage (f:=fun a : ℝ => coords (twist a θ))
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coords,twist] <;> fun_prop
  have z (θ : Parameters) : 0∈V θ := by
    change coords (twist 0 θ) ∈ B
    have eq : coords (twist 0 θ)=0 := by funext i; fin_cases i <;> simp [coords,twist]
    rwa [eq]
  have oo := fin.isOpen_biInter (f:=V) fun θ _ => vo θ
  have oz : (0:ℝ) ∈ ⋂ θ∈Θ, V θ := by simp only [Set.mem_iInter]; exact fun θ _ => z θ
  obtain ⟨δ,hp,inside⟩:=Metric.isOpen_iff.mp oo 0 oz
  have hh : δ/2 ∈ Metric.ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)];linarith
  refine ⟨δ/2,by linarith,?_⟩
  change ∀ θ∈Θ, δ/2∈V θ
  simpa only [Set.mem_iInter] using (inside hh)

theorem finite_dense_max {Θ : Set Parameters} (fin : Θ.Finite) (ne : Θ.Nonempty) :
    IsGreatest {r | hasDense Θ 2 r} 20 := by
  refine ⟨PrefixTwenty.Data.fixedMenu_dense_twenty ne,?_⟩
  intro r hr
  change hasDense Θ 2 r at hr
  have up := finite_two_upper fin (Or.inr hr)
  obtain ⟨_,p,d,_,att,_⟩:=hr.nonempty
  have n21 := (forbidden att).1
  have n22 : r≠22 := by rintro rfl; exact finite_not_dense fin hr
  omega
#print axioms finite_not_dense
#print axioms finite_dense_max
end MF25.Prefix22
