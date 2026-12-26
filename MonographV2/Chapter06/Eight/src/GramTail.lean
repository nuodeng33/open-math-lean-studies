import GramCharge
namespace MF25.ChapterSix.GramTail
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.GramCharge
open scoped Polynomial
noncomputable section
def cross (a b : Fin 4 → ℝ) : ℝ := a 0*b 1+a 1*b 0+a 2*b 3+a 3*b 2
def form : Form 4 := LinearMap.mk₂ ℝ cross
  (by intros; simp only [cross,Pi.add_apply]; ring)
  (by intros; simp only [cross,Pi.smul_apply,smul_eq_mul]; ring)
  (by intros; simp only [cross,Pi.add_apply]; ring)
  (by intros; simp only [cross,Pi.smul_apply,smul_eq_mul]; ring)
theorem form_sym (a b : Fin 4 → ℝ) : form a b=form b a := by change cross a b=cross b a; unfold cross;ring

variable {D : Finset ℕ} {e : ℕ → ℝ[X]} {w x y u v f : ℝ[X]} {V : Reg}
def lin (D : Finset ℕ) (e : ℕ → ℝ[X]) (p : ℕ → ℝ) := ∑ i∈D, C (p i)*e i
def mat (D : Finset ℕ) (e : ℕ → ℝ[X]) (g : ℕ → ℕ → ℝ) :=
  ∑ i∈D, ∑ j∈D, C (g i j)*(e i*e j)
theorem mat_add (g h : ℕ → ℕ → ℝ) :
    mat D e (fun i j => g i j + h i j) = mat D e g + mat D e h := by
  simp only [mat,map_add,add_mul,Finset.sum_add_distrib]

theorem mat_prod (a b : ℕ → ℝ) : mat D e (fun i j => a i*b j) = lin D e a*lin D e b := by
  unfold mat lin
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl;intro i _; apply Finset.sum_congr rfl;intro j _;ring

theorem repr_pos (hg : GateRows V D e) (hp : x∈V) (hz : x.coeff 0=0) :
    lin (D.erase 0) e x.coeff = x := by
  classical
  change (∑ i∈D.erase 0, C (x.coeff i)*e i)=x
  have hh := hg.reconstruct hp
  change (∑ i∈D, C (x.coeff i)*e i)=x at hh
  by_cases ha : 0∈D
  · have he := Finset.sum_erase_add D (fun i => C (x.coeff i)*e i) ha
    simpa [hz] using he.trans hh
  simpa [Finset.erase_eq_of_notMem ha] using hh

def vector (x y u v : ℝ[X]) (i : ℕ) : Fin 4 → ℝ := ![x.coeff i,y.coeff i,u.coeff i,v.coeff i]

theorem gram_product (hg : GateRows V D e)
    (hx : x∈V) (hy : y∈V) (hu : u∈V) (hv : v∈V)
    (cx : x.coeff 0=0) (cy : y.coeff 0=0) (cu : u.coeff 0=0) (cv : v.coeff 0=0) :
    mat (D.erase 0) e (fun i j => form (vector x y u v i) (vector x y u v j)) =
      (2:ℝ[X])*(x*y+u*v) := by
  let A := D.erase 0
  change mat A e (fun i j => x.coeff i*y.coeff j + y.coeff i*x.coeff j +
    u.coeff i*v.coeff j + v.coeff i*u.coeff j) = _
  rw [mat_add,mat_add,mat_add,mat_prod,mat_prod,mat_prod,mat_prod]
  dsimp only [A]
  rw [repr_pos hg hx cx,repr_pos hg hy cy,repr_pos hg hu cu,repr_pos hg hv cv];ring

theorem pay_products {s : Finset ℝ} (hg : GateRows V D e) (hr : Recorded s D e) (h0 : 0∈D)
    (hn : D.card=8) {H : ℕ} (hH : H ∈ D) (hall : ∀ i∈D, i≤H)
    (hw : w∈V) (hx : x∈V) (hy : y∈V) (hu : u∈V) (hv : v∈V)
    (cx : x.coeff 0=0) (cy : y.coeff 0=0) (cu : u.coeff 0=0) (cv : v.coeff 0=0)
    (eq : f = w+(x*y+u*v)) (hd : f.natDegree=56) :
    ∃ t : Finset ℝ, Known t f ∧ t.card≤s.card+8+(if 56<H+H then 21 else 22) := by
  classical
  let A := D.erase 0
  have ha : A.card=7 := by rw [Finset.card_erase_of_mem h0,hn]
  let vs := vector x y u v
  let cut := decide (56<H+H)
  have hcut : cut=true → ∃ h∈A, form (vs h) (vs h)=0 := by
    intro hcut
    have hh : 56<H+H := of_decide_eq_true hcut
    refine ⟨H,Finset.mem_erase.mpr ⟨by omega,hH⟩,?_⟩
    have hb := hg.bounded hall
    have hzero := coeff_eq_zero_of_natDegree_lt (show f.natDegree<H+H by omega)
    have hwz := coeff_eq_zero_of_natDegree_lt (show w.natDegree<H+H by have := hb w hw;omega)
    rw [eq,coeff_add,hwz,zero_add,coeff_add,coeff_mul_add_eq_of_natDegree_le (hb x hx) (hb y hy),
      coeff_mul_add_eq_of_natDegree_le (hb u hu) (hb v hv)] at hzero
    change x.coeff H*y.coeff H+y.coeff H*x.coeff H+u.coeff H*v.coeff H+v.coeff H*u.coeff H=0
    nlinarith only [hzero]
  obtain ⟨t,ht,hgval⟩ := seven_four form (v:=vs) (fun i j => form_sym _ _) ha cut hcut
  let t' := recordRows s D w ∪ t
  have hs : s⊆t' := (incl_record ..).trans Finset.subset_union_left
  have htw : Known t' w := ((hr.mono (incl_record ..)).recover hg hw (fun i hi => record_known s w hi)).mono
    Finset.subset_union_left
  have hmat : Known t' (mat A e (fun i j => form (vs i) (vs j))) := by
    apply known_sum;intro i hi;apply known_sum;intro j hj
    exact (((hr _ (Finset.mem_of_mem_erase hi)).mono hs).mul ((hr _ (Finset.mem_of_mem_erase hj)).mono hs)).scale
      (scalars_mono Finset.subset_union_right (hgval _ hi _ hj))
  rw [gram_product hg hx hy hu hv cx cy cu cv] at hmat
  have half : (2:ℝ)⁻¹ ∈ scalars t' := inv_mem (by norm_num)
  have shr := hmat.scale half
  have he : C (2:ℝ)⁻¹ * (2*(x*y+u*v))=x*y+u*v := by
    rw [←mul_assoc,show (2:ℝ[X])=C (2:ℝ) from (map_ofNat C 2).symm,←map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  rw [he] at shr
  refine ⟨t',eq ▸ htw.add shr,?_⟩
  have hc := Finset.card_union_le (recordRows s D w) t
  have hc' := record_size s D w
  rw [hn] at hc'
  change t'.card≤_ at hc
  by_cases hz : 56<H+H <;> simp [cut,hz] at ht ⊢ <;> omega

theorem two_last {l : GateWord} {a b z A B Z : ℕ}
    (hist : GateHistory ((A,B,Z)::(a,b,z)::l) V) (hlen : l.length=6)
    (ha : A<z) (hb : B<z)
    (hf : f∈V) (hd : f.natDegree=56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => f.coeff i.val)) :
    57≤MainBudget.total l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22) := by
  classical
  cases hist with
  | @push _ _ P Q _ _ _ prev hP hQ hDP hDQ _ _ _ =>
    obtain ⟨w',hw',r,hr'⟩ := mem_augment.mp hf
    cases prev with
    | @push _ U X Y _ _ _ prior hX hY _ _ _ _ pay =>
      obtain ⟨w,hw,c,hcw⟩ := mem_augment.mp hw'
      obtain ⟨e,s,hg,hr,hk⟩ := (MainBudget.exact_budget prior).1
      obtain ⟨ee,_,hn,_,_⟩ := pay
      have hpu := (RealHistory.pivot_slice_stable hg hn le_sup_left (hDP.trans_lt ha)).mp hP.mem
      have hqu := (RealHistory.pivot_slice_stable hg hn le_sup_left (hDQ.trans_lt hb)).mp hQ.mem
      let D := gatePivots l
      have h₀ : 0∈D := by
        change 0∈gatePivots l
        clear * - l
        induction l with
        | nil => decide
        | cons x l ih => exact Finset.mem_insert_of_mem ih
      have hH : gateHeight D ∈ D := by
        obtain ⟨x,hx,hh⟩ := Finset.exists_mem_eq_sup D ⟨0,h₀⟩ id
        change D.sup id ∈ D
        rw [hh];exact hx
      have hnD : D.card=8 := by rw [show D=gatePivots l from rfl,prior.card,hlen]
      have h₁ : C c*X ∈ U := by simpa only [smul_eq_C_mul] using U.smul_mem c hX.mem
      have h₂ : C r*P ∈ U := by simpa only [smul_eq_C_mul] using U.smul_mem r hpu
      have he : f=w+(C c*X*Y+C r*P*Q) := by
        rw [←hr',←hcw,smul_eq_C_mul,smul_eq_C_mul];ring
      obtain ⟨t,known,size⟩ := pay_products hg hr h₀ hnD hH (fun i hi => Finset.le_sup (f:=id) hi)
        hw h₁ hY.mem h₂ hqu (by simp [hX.vanishes]) hY.vanishes (by simp [hP.vanishes]) hQ.vanishes he hd
      exact (RealHistory.independent_cost hi known).trans (size.trans (Nat.add_le_add_right (Nat.add_le_add_right hk 8) _))

#print axioms two_last
#print axioms gram_product
#print axioms pay_products
end
end MF25.ChapterSix.GramTail
