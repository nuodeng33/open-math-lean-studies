module

public import RankCompetition.NR01.TransferThirtyTail

/-! An incidence cannot be immediately followed on both
sides by positions of the two chosen blocks. The two
terms in the joint identity would have one of nine
excluded values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {z : Site}

def endRatios : Finset (Site × Site) := {(0,2),(27,28),(26,27)}

theorem end_exclusion {a b c d : Site} (ha : (a,b) ∈ endRatios) (hc : (c,d) ∈ endRatios)
    (he : value 28*value b*value d = value 29*(value a*value d + value c*value b)) : False := by
  have hh := (((reduction 28).mul (reduction b)).mul (reduction d)).transfer
    ((reduction 29).mul (((reduction a).mul (reduction d)).add ((reduction c).mul (reduction b)))) (by
      unfold sample
      unfold value at he
      linear_combination 8*he)
  simp only [endRatios,mem_insert,mem_singleton,Prod.mk.injEq] at ha hc
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert hh <;> decide +kernel

namespace Block

variable (P : Block F)

lemma forward_ratio (hp : 1 ∈ P.C) :
    ∃ a b, (a,b) ∈ endRatios ∧ value a = P.factor 0 29*value b := by
  by_cases hn : 29 ∈ P.C
  · refine ⟨0,2,by simp [endRatios],?_⟩
    rw [factor,F.X.off.mp (P.other P.zero hn (by decide)),zero_div,zero_mul]
    exact (zeros _).mpr (.inl rfl)
  obtain ⟨z,hz⟩ := P.reflect.advance
  have ht : P.Touch := ⟨0,P.zero,hp⟩
  obtain ⟨k,_,_,hy,_,hk⟩ := P.reflect.gate hz
  have hi := P.reflect_d.mp (P.reflect.member hz)
  have hu : F.X.Step 0 29 k := hk
  have hv : k ∉ F.Y.mask (1-z) := hy
  have he := P.along P.zero hi hu
  rw [F.Y.off.mp hv,mul_zero,add_zero,zero_add] at he
  rcases P.forward ht hn hz with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨27,28,by simp [endRatios],he⟩
  exact ⟨26,27,by simp [endRatios],he⟩

lemma next_conflict (Q : Block F.swap) (hp : 1 ∈ P.C) (hq : 1 ∈ Q.C) : False := by
  obtain ⟨z,hz⟩ := P.advance
  obtain ⟨w,hw⟩ := Q.advance
  have he := P.joint Q hw hz
  rw [(P.cut hz).mp hp,(Q.cut hw).mp hq] at he
  change value 28 = _ at he
  obtain ⟨a,b,ha,he₁⟩ := P.forward_ratio hp
  obtain ⟨c,d,hc,he₂⟩ := Q.forward_ratio hq
  apply end_exclusion ha hc
  rw [he,he₁,he₂]
  ring

end Block

end RankCompetition.NR01.Odd.Thirty
