import CF151.Final
import BReflection.TransferResidueConsumer
import BReflection.TenthGArchiveMap01
import BReflection.TenthGTableDef

/-! The remaining normalized chart of the TenthG table uses exactly the
nine generators of the original system 151. In particular this applies
at r=0, x=0 and r+12x=0, with no inversion of those coordinates. -/
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 48000

theorem original_words_151 : System151.orig=orig_a151 := by rfl

theorem consume_a151 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a151 j) (chartVal x ∘ slot_a151)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have hh : orig_a151.all (fun u => decide (unpackSPoly 2502 u=unpackSPoly 512 u))=true := by
    decide +kernel
  have hraw := kills_a151 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=2502) System151.orig x
  · intro u hu
    rw [original_words_151] at hu
    have eq := of_decide_eq_true (List.all_eq_true.mp hh u hu)
    rw [eq]
    exact hraw _ hu
  · exact System151.sys151_reflection_free_tenth_g_g000_unit_ideal

theorem g000_exclusion {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hcut : TableCuts z 0 0 false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 0 false) j) z=0) : False := by
  obtain ⟨ha,_,_,_,hu,hz9⟩ := hcut
  change z 0=1 at ha
  change ∀ j,evalTerms (chartTerms mode_a151 j) z=0 at hz
  let x : ℕ → K := fun i => if h : i<7 then
    (![z 1,z 4,z 3,z 8,z 5,z 7,z 2] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a151=z := by
    funext i
    fin_cases i <;> norm_num [chartVal,x,slot_a151,Function.comp_apply,ha,hu,hz9]
  exact consume_a151 x (by simpa only [he] using hz)

#print axioms original_words_151
#print axioms consume_a151
#print axioms g000_exclusion
end
end MultiplicationBudget.BReflection.TenthG
