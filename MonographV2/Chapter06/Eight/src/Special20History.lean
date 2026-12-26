import Special20Algebra
namespace MF25.ChapterSix.Special20
open Polynomial StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
def low : Finset ℕ:={1,2,4,8}
def word6 : GateWord := [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]
def word7 : GateWord := (20,20,28)::word6
def word8 : GateWord := (28,28,56)::word7
private theorem cap6 : gateSpent word6 ≤ 26 := by decide +kernel
private theorem hpiv : gatePivots word6=piv := by decide
private theorem small_input {V:Reg} {e:ℕ→ℝ[X]} {p:ℝ[X]} {s t:Finset ℝ}
    (g:GateRows V piv e) (r:Recorded s piv e) (h:GateInput V p) (hd:p.natDegree=20)
    (hs:s⊆t) (hr:∀j∈low,p.coeff j∈t) (h16:p.coeff 16∈t) : Known t p := by
  apply (r.operand g h).mono
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact hs hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  rw [hd] at hi
  have hh : i∈insert 16 low := by
    have eq : lowInputs piv 20=insert 16 low := by decide
    simpa only [eq] using hi
  rcases Finset.mem_insert.mp hh with rfl|h'
  · exact h16
  exact hr _ h'
private theorem step_degree {V : Reg} {D : Finset ℕ} {p:ℝ[X]} {e:ℕ→ℝ[X]} {z k:ℕ}
    (g:GateRows V D e) (hn:p∉V) (pay:Funded (augment V p) (insert z D) k):
    (rowRemainder D e p).natDegree=z := by
  obtain ⟨f,_,gf,_,_⟩:=pay
  have hm : rowRemainder D e p ∈ augment V p :=
    (augment V p).sub_mem (new_mem V p) (old_mem (g.proj_mem p))
  obtain ⟨hz,hd⟩:=g.enter hn
  exact (Finset.mem_insert.mp (gf.shape _ hm hz)).resolve_right hd
def Bound (V : Reg) (D:Finset ℕ) (k:ℕ) := ∃ (e:ℕ→ℝ[X]) (s t:Finset ℝ),
  GateRows V D e ∧ Recorded t D e ∧ (t:Set ℝ)⊆M.closure (s:Set ℝ) ∧ s.card ≤ k
private theorem seven {V:Reg} (h:GateHistory word7 V) : Bound V (insert 28 piv) 34 := by
  cases h with
  | @push _ V p q _ _ _ prev hp hq ha hb hn _ pay =>
    obtain ⟨e,s,g,r,cc⟩:=prev.funded
    change Funded _ (insert 28 (gatePivots word6)) _ at pay
    rw [hpiv] at pay g r
    have hz:=step_degree g hn pay
    obtain ⟨hg,hh⟩:=high_symmetric g hp hq ha hb hz.le
    have e20:=r 20 (by decide); have e16:=r 16 (by decide); have e40:=r 40 (by decide)
    have hs : p.coeff 16+q.coeff 16∈scalars s := hg ▸ (scalars s).sub_mem (e40 36) (e20.mul e20 36)
    have hm : p.coeff 16*q.coeff 16∈scalars s := hh ▸ (scalars s).sub_mem
      ((scalars s).sub_mem (e40 32) (e20.mul e20 32)) ((scalars s).mul_mem hs (e20.mul e16 32))
    let u:=recordRows s low p
    let c:=recordRows u low q
    let t:=insert (p.coeff 16) (insert (q.coeff 16) c)
    have su : s⊆u := incl_record ..
    have uc : u⊆c := incl_record ..
    have ct : c⊆t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have st:= (su.trans uc).trans ct
    have rp : Known t p := small_input g r hp ha st
      (fun _ hj => ct (uc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))) (Finset.mem_insert_self ..)
    have rq : Known t q := small_input g r hq hb st
      (fun _ hj => ct (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨_,_,_,_,gn⟩:=g.new_column hn
    rw [hz] at gn
    refine ⟨_,c,t,gn,(r.mono st).with_column ((r.mono st).pay_product (rp.mul rq)) _,?_,?_⟩
    · intro x hx
      change x∈insert (p.coeff 16) (insert (q.coeff 16) c) at hx
      rcases Finset.mem_insert.mp hx with h|h
      · exact h ▸ M.closure_subset_closure (show (s:Set ℝ)⊆c from su.trans uc) (quadratic_closes hs hm)
      rcases Finset.mem_insert.mp h with h|h
      · have hs':q.coeff 16+p.coeff 16∈scalars s := by rwa [add_comm]
        have hm':q.coeff 16*p.coeff 16∈scalars s := by rwa [mul_comm]
        exact h ▸ M.closure_subset_closure (show (s:Set ℝ)⊆c from su.trans uc) (quadratic_closes hs' hm')
      exact in_closure (scalar_recorded h)
    have h1:=record_size s low p; have h2:=record_size u low q
    have hl : low.card=4 := by decide
    have h6:=cap6
    change s.card ≤ gateSpent word6 at cc
    change u.card≤_ at h1;change c.card≤_ at h2
    omega
theorem special_terminal {V:Reg} {f:ℝ[X]} (h:GateHistory word8 V) (hf:f∈V) :
    ¬ AlgebraicIndependent ℚ (fun j:Fin 57=>f.coeff j.val) := by
  cases h with
  | @push _ V p q _ _ _ prev hp hq ha hb hn _ pay =>
    obtain ⟨e,s,t,g,r,ct,cs⟩:=seven prev
    change Funded _ (insert 56 (insert 28 (gatePivots word6))) _ at pay
    rw [hpiv] at pay
    have hz:=step_degree g hn pay
    obtain ⟨u,tu,hu,cu⟩:=r.product g hp hq
    rw [ha,hb] at cu
    have hd : (lowInputs (insert 28 piv) 28).card=6 := by decide
    obtain ⟨_,_,_,_,gn⟩:=g.new_column hn
    rw [hz] at gn
    have rn:=(r.mono tu).with_column ((r.mono tu).pay_product hu) 56
    let d:=insert 56 (insert 28 piv)
    let w:=recordRows u d f
    have uw : u⊆w := incl_record ..
    have fw:Known w f := (rn.mono uw).recover gn hf (fun _ hj=>record_known u f hj)
    obtain ⟨v,hw,cv⟩:=book ct (tu.trans uw)
    have dc:d.card=10 := by decide
    have cw:w.card≤u.card+d.card:=record_size ..
    intro hi; have hk:=independent_cost hw fw hi
    omega
#print axioms special_terminal
end
end MF25.ChapterSix.Special20
