module
public import StructureCompetition.Physical45.FiveReductionPairs
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open MvPolynomial
noncomputable section
abbrev K := ZMod 2917
noncomputable def embed : K →+* E := ZMod.castHom (by rfl : 2917 ∣ 2917) E
def FRed (x : ℝ) (u : K) : Prop := Red x (embed u)
lemma FRed.of_nat (n : ℕ) : FRed (n:ℝ) (n:K) := by simpa [FRed] using Red.of_nat n
lemma FRed.add {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) : FRed (x+y) (a+b) := by simpa [FRed] using (Red.add h k)
lemma FRed.neg {x : ℝ} {a : K} (h:FRed x a) : FRed (-x) (-a) := by simpa [FRed] using (Red.neg h)
lemma FRed.mul {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) : FRed (x*y) (a*b) := by simpa [FRed] using (Red.mul h k)
lemma FRed.div {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) (hn:b≠0) : FRed (x/y) (a/b) := by
 have d : embed b≠0 := by simpa using embed.injective.ne hn
 simpa [FRed] using (Red.div h k d)
lemma FRed.pow {x : ℝ} {a : K} (h:FRed x a) (n : ℕ) : FRed (x^n) (a^n) := by simpa [FRed] using (Red.pow h n)
theorem FRed.det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) K}
 (h : ∀ i j,FRed (A i j) (B i j)) (hn : B.det≠0) : A.det≠0 := by
 apply determinant_nonzero (B:=embed.mapMatrix B) h
 rw [←RingHom.map_det]; simpa using embed.injective.ne hn
theorem FRed.polynomial {σ : Type*} (f : MvPolynomial σ ℤ) {x : σ→ℝ} {u : σ→K} (h : ∀ i,FRed (x i) (u i)) :
 FRed (eval₂ (Int.castRingHom ℝ) x f) (eval₂ (Int.castRingHom K) u f) := by
 induction f using MvPolynomial.induction_on with
 | C n => simp only [eval₂_C,Int.coe_castRingHom]; unfold FRed; rw [map_intCast]; exact Red.of_int n
 | add p q hp hq => simpa only [eval₂_add] using hp.add hq
 | mul_X p i hp => simpa only [eval₂_mul,eval₂_X] using hp.mul (h i)
def scaleClasses : Finset K := {151,473,2293}
def markClasses : Finset K := {1008,1085,1549,2022,2399}
private theorem classes3 {e:E} (h:e=151 ∨ e=473 ∨ e=2293) :
 ∃ a∈scaleClasses,embed a=e := by
 rcases h with h|h|h
 · exact ⟨151,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨473,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨2293,by decide,by simp [map_ofNat,h]⟩
private theorem classes5 {e:E} (h:e=1008 ∨ e=1085 ∨ e=1549 ∨ e=2022 ∨ e=2399) :
 ∃ a∈markClasses,embed a=e := by
 rcases h with h|h|h|h|h
 · exact ⟨1008,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨1085,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨1549,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨2022,by decide,by simp [map_ofNat,h]⟩
 · exact ⟨2399,by decide,by simp [map_ofNat,h]⟩
theorem all_modular_triples {k p q:ℝ} (hk:k^3=alpha5) (hp:marks5 p=0) (hq:marks5 q=0) (hne:p≠q):
 ∃ a∈scaleClasses,∃ b∈markClasses,∃ c∈markClasses,b≠c ∧ FRed k a ∧ FRed p b ∧ FRed q c := by
 obtain ⟨u,v,w,uk,vp,wq,n,uu,vv,ww⟩:=physical_all_residues hk hp hq hne
 obtain ⟨a,ha,rfl⟩:=classes3 uu
 obtain ⟨b,hb,rfl⟩:=classes5 vv
 obtain ⟨c,hc,rfl⟩:=classes5 ww
 exact ⟨a,ha,b,hb,c,hc,fun h=>n (congrArg embed h),uk,vp,wq⟩
#print axioms all_modular_triples
#print axioms FRed.polynomial
end
end StructureCompetition.Physical45.Radial.FiveReduction
