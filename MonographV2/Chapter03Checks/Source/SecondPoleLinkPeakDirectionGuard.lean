import SecondPoleLinkPeakDirectionWiring
import Mathlib.Tactic.LinearCombination

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharP K 31]
    {x : Fin 11→K} {d : Key} {n : ℕ} {p : Wiring n}

theorem Wiring.constant (q : ℕ) (i : Fin 11) (e : p.valid d=true)
    (digit : Balanced.digitCheck p.slot (face d.mode i)=true)
    (value : Balanced.packedRow p.slot (face d.mode i)=[(0,q)]) (nz : ¬31∣q)
    (h : Marked d x) : False := by
  have b := Balanced.packedRow_eval p.slot (face d.mode i) (p.data x 0)
    (Balanced.digitCheck_sound _ _ digit)
  rw [value,p.recover e h 0,h.system i] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact nz ((CharP.cast_eq_zero_iff K 31 q).mp b)

theorem Wiring.guarded {raw : List ℕ} {fuel last : ℕ}
    {rows : List (Fin 11)}
    (e : p.ok d fuel rows raw=true) (r : Pending.excludes n fuel (raw++[last]))
    (h : Marked d x) (j : Fin 11) (c : K)
    (inv : ∀ t : K,t*(x j-c)=1 → evalSPoly n (p.data x t) (unpackSPoly fuel last)=0) :
    x j=c := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  by_contra ne
  apply r (p.data x (x j-c)⁻¹)
  intro u hu
  rcases List.mem_append.mp hu with a|a
  · exact Wiring.row e h _ u a
  rw [List.mem_singleton.mp a]
  exact inv _ (inv_mul_cancel₀ (sub_ne_zero.mpr ne))

omit [CharP K 31] in
theorem unit_var (x : ℕ→K) : ∀ n i j : ℕ, j<n → evalMKey x n i (32^j)=x (i+j)
  | 0,_,_,h => (Nat.not_lt_zero _ h).elim
  | n+1,i,0,_ => by
    rw [pow_zero,evalMKey,Nat.mod_eq_of_lt (by decide : 1<32),pow_one,
      Nat.div_eq_of_lt (by decide : 1<32),evalMKey_zero,mul_one,Nat.add_zero]
  | n+1,i,j+1,h => by
    rw [pow_succ,evalMKey,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0<32),
      pow_zero,one_mul,unit_var x n (i+1) j (by omega)]
    rw [show i+1+j=i+(j+1) by omega]

#print axioms unit_var

theorem inverse_zero {z t : K} (h : t*(z-0)=1) : 30+(z*t+0)=0 := by
  have p : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  linear_combination h+p

theorem inverse_seven {z t : K} (h : t*(z-7)=1) :
    30+(24*t+(z*t+0))=0 := by
  have p : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  linear_combination h+(1+t)*p

theorem inverse_nine {z t : K} (h : t*(z-9)=1) :
    30+(22*t+(z*t+0))=0 := by
  have p : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  linear_combination h+(1+t)*p

#print axioms Wiring.constant
#print axioms Wiring.guarded
#print axioms inverse_zero
#print axioms inverse_seven
#print axioms inverse_nine

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
