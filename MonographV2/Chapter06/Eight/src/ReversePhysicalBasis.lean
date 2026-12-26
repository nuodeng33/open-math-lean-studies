import GateWordPrefix
import OriginalHistory56
namespace MF25.ChapterSix.PhysicalWord
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
/-- Input coordinates before the degree-a head, in the actual (possibly not monic)
registers retained by the chart, rather than a separately chosen reduced basis. -/
def under (D:Finset ℕ) (r:ℕ→ℝ[X]) (a:ℕ) : Reg :=
    Submodule.span ℝ {q | ∃ i∈D, i<a ∧ r i=q}
theorem under_mono {D r} {a b:ℕ} (h:a≤b) : under D r a ≤ under D r b := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,lt,rfl⟩;exact ⟨i,hi,lt.trans_le h,rfl⟩
private theorem top_drop {p r:ℝ[X]} (nr:r≠0) (h:p.natDegree=r.natDegree) :
    p-C (p.leadingCoeff/r.leadingCoeff)*r=0 ∨
    (p-C (p.leadingCoeff/r.leadingCoeff)*r).natDegree < p.natDegree := by
  let t:=p-C (p.leadingCoeff/r.leadingCoeff)*r
  by_cases ht:t=0
  · exact Or.inl ht
  have le : t.natDegree≤p.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans h.ge))
  have hc : t.coeff p.natDegree=0 := by
    rw [show t=p-C _*r from rfl,coeff_sub,coeff_natDegree,coeff_C_mul,h,coeff_natDegree,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr nr),sub_self]
  exact Or.inr (lt_of_le_of_ne le fun eq=>leadingCoeff_ne_zero.mpr ht
    (by rwa [←eq,coeff_natDegree] at hc))
theorem raw_lower_span {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p} (hp:p∈V) :
    p∈under D r (p.natDegree+1) := by
  have aux (n:ℕ) : ∀ q∈V, q.natDegree=n → q∈under D r (n+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq dq
      by_cases z:q=0
      · exact by rw [z]; exact (under D r (n+1)).zero_mem
      have hn : n∈D := dq ▸ h.shape q hq z
      obtain ⟨hr,nr,dr⟩:=cols n hn
      let c:=q.leadingCoeff/(r n).leadingCoeff
      let t:=q-C c*r n
      have mt : t∈V := V.sub_mem hq (mul_C_mem c hr)
      have low : t∈under D r (n+1) := by
        rcases top_drop nr (dq.trans dr.symm) with eq|lt
        · exact by rw [show t=0 from eq];exact (under D r (n+1)).zero_mem
        · exact under_mono (Nat.succ_le_succ (lt.trans_eq dq).le)
            (ih t.natDegree (lt.trans_eq dq) t mt rfl)
      have rlow : r n∈under D r (n+1) := Submodule.subset_span ⟨n,hn,Nat.lt_succ_self _,rfl⟩
      simpa only [t,sub_add_cancel] using (under D r (n+1)).add_mem low (mul_C_mem c rlow)
  exact aux _ p hp rfl
theorem actual_factor {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p} (hp:p∈V) (np:p≠0) :
    ∃ c:ℝ, c≠0 ∧ ∃ L∈under D r p.natDegree, p=C c*(r p.natDegree+L) := by
  let a:=p.natDegree
  obtain ⟨hr,nr,dr⟩:=cols a (h.shape p hp np)
  let c:=p.leadingCoeff/(r a).leadingCoeff
  have nc:c≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nr)
  let t:=p-C c*r a
  have mt : t∈V := V.sub_mem hp (mul_C_mem c hr)
  have low : t∈under D r a := by
    rcases top_drop nr dr.symm with eq|lt
    · exact by rw [show t=0 from eq];exact (under D r a).zero_mem
    · exact under_mono (Nat.succ_le_of_lt lt) (raw_lower_span h cols mt)
  refine ⟨c,nc,C c⁻¹*t,mul_C_mem _ low,?_⟩
  rw [mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ nc,map_one,one_mul]
  dsimp only [t]
  abel
/-- At the unique repeated head, if no old pivot lies strictly between the
intended new pivot and the cancelled top then the unreduced product difference
already has the exact new degree (it is not merely bounded above). -/
theorem cancellation_exact {D : Finset ℕ} {V W : Reg} {e f : ℕ→ℝ[X]} {u:ℝ[X]} {z t:ℕ}
    (old:GateRows V D e) (new:GateRows W (insert z D) f) (inc:V≤W) (hu:u∈W) (out:u∉V)
    (lt:u.natDegree<t) (gap:∀ i ∈ D, z < i → t ≤ i) : u.natDegree=z := by
  have nz : u≠0 := fun eq=>out (by rw [eq];exact V.zero_mem)
  rcases Finset.mem_insert.mp (new.shape u hu nz) with hx|hx
  · exact hx
  rcases lt_trichotomy u.natDegree z with lo|eq|hi
  · exact False.elim (out ((pivot_slice_stable old new inc lo).mp hu))
  · exact eq
  · exact False.elim (lt.not_ge (gap _ hx hi))
def combination (D:Finset ℕ) (r:ℕ→ℝ[X]) (a:ℕ) (v:ℕ→ℝ) : ℝ[X] :=
  ∑ i∈D.filter (·<a), C (v i)*r i
theorem coordinates {D r a} {q:ℝ[X]} (hq:q∈under D r a) :
    ∃ v:ℕ→ℝ, combination D r a v=q := by
  classical
  have e : {y:ℝ[X]|∃ i∈D,i<a ∧ r i=y} = r '' (↑(D.filter (·<a)): Set ℕ) := by
    ext y;simp [and_assoc]
  rw [under,e] at hq
  obtain ⟨v,hv⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hq
  exact ⟨v,by simpa only [combination,Polynomial.smul_eq_C_mul] using hv⟩
theorem raw_product_lift {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p q:ℝ[X]}
    (hp:p∈V) (hq:q∈V) (np:p≠0) (nq:q≠0) :
    ∃ A B:ℕ→ℝ, augment V (p*q)=augment V
      ((r p.natDegree+combination D r p.natDegree A)*
       (r q.natDegree+combination D r q.natDegree B)) := by
  obtain ⟨c,nc,L,hL,ep⟩:=actual_factor h cols hp np
  obtain ⟨d,nd,M,hM,eq⟩:=actual_factor h cols hq nq
  obtain ⟨A,hA⟩:=coordinates hL
  obtain ⟨B,hB⟩:=coordinates hM
  refine ⟨A,B,?_⟩
  rw [hA,hB]
  have ee : p*q=C (c*d)*((r p.natDegree+L)*(r q.natDegree+M)) := by
    calc p*q = (C c*(r p.natDegree+L))*(C d*(r q.natDegree+M)) := congrArg₂ (·*·) ep eq
         _ = _ := by rw [map_mul];ring
  rw [ee,augment_scale V (mul_ne_zero nc nd)]
#print axioms raw_product_lift

#print axioms actual_factor
#print axioms cancellation_exact
end
end MF25.ChapterSix.PhysicalWord
