import HigherAlternative
import FourChartNear
namespace MF01.General
open Polynomial Filter Set
open scoped Topology
open MF01.FourBoundary
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
theorem low_open {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) (hm:3≤m)
    (p:P₀) (u d:ℕ→ℕ→ℝ) (hf:topPlus u d m (F p))
    (hg:4≤m → chartGood (lowRaw u d)) :
    ∃ (r:P₀→Five) (U:Set P₀), IsOpen U ∧ p∈U ∧ ContinuousOn r U ∧ r p=lowRaw u d ∧
     (∀ q∈U, (∃ u' d',topPlus u' d' m (F q)) →
       -2*(r q).1*(r q).2.1=lowAlpha (F q) m ∧
       (4≤m → chart (r q)=lowData (F q) m)) := by
  by_cases hm4:4≤m
  · obtain ⟨r,V,hV,hp,hr,hb,he⟩ := chart_local_section_open (lowRaw u d) (hg hm4)
    let f:=fun q:P₀=>lowData (F q) m
    have hfc:Continuous f:=(lowData_smooth hF m).continuous
    have hfl:f p=chart (lowRaw u d):=lowData_exact u d m (F p) hf hm4
    refine ⟨r∘f,f ⁻¹' V,hV.preimage hfc,?_,hr.comp hfc.continuousOn (fun _ hx=>hx),?_,?_⟩
    · change f p∈V
      rw [hfl]
      exact hp
    · change r (f p)=_
      rw [hfl,hb]
    · intro q hq hq'
      have H:=he (f q) hq (lowData_delta_nonnegative m (F q) hm4 hq')
      exact ⟨congrArg (fun z:Four=>z.1) H,fun _=>H⟩
  · obtain ⟨r,hr,hb,he⟩:=low3_section hF m hm p u d hf
    let f:=fun q:P₀=>((r q).1,(r q).2,(lowRaw u d).2.2)
    have hfc:Continuous f:=hr.fst.prodMk (hr.snd.prodMk continuous_const)
    refine ⟨f,univ,isOpen_univ,mem_univ _,hfc.continuousOn,?_,?_⟩
    · unfold f
      rw [hb]
      rfl
    · intro q _ _
      exact ⟨he q,fun h=>False.elim (hm4 h)⟩
#print axioms low_open
end
end MF01.General
