import BReflection.NinthChartTerms
import BReflection.TransferSoundness
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000

def encode31 : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,e => e 0+32*encode31 n (fun i=>e i.succ)

theorem eval_encode31 {A : Type*} [CommRing A] (x : ℕ→A) (n j : ℕ) (e : Fin n→ℕ) (he : ∀ i,e i<32) :
    evalMKey x n j (encode31 n e)=∏ i : Fin n,x (j+i.val)^(e i) := by
  induction n generalizing j with
  | zero => simp [evalMKey]
  | succ n ih =>
    rw [encode31,evalMKey]
    have hm : (e 0+32*encode31 n (fun i=>e i.succ))%32=e 0 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0)]
    have hd : (e 0+32*encode31 n (fun i=>e i.succ))/32=encode31 n (fun i=>e i.succ) := by rw [Nat.add_mul_div_left _ _ (by decide : 0<32),Nat.div_eq_of_lt (he 0),Nat.zero_add]
    rw [hm,hd,ih (j+1) (fun i=>e i.succ) (fun i=>he i.succ),Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show j+1+i.val=j+(i.val+1) by omega]

def slotExp {n : ℕ} (slot : Fin 10→Fin (n+2)) (e : Fin 10→ℕ) (k : Fin (n+2)) : ℕ := ∑ i∈Finset.univ.filter (fun i=>slot i=k),e i
def freeExp {n : ℕ} (slot : Fin 10→Fin (n+2)) (e : Fin 10→ℕ) (i : Fin n) : ℕ := slotExp slot e i.succ.succ
def chartVal {A : Type*} [CommRing A] {n : ℕ} (x : ℕ→A) (i : Fin (n+2)) : A := if i.val=0 then 0 else if i.val=1 then 1 else x (i.val-2)

theorem chart_monomial_group {A : Type*} [CommRing A] {n : ℕ} (slot : Fin 10→Fin (n+2)) (e : Fin 10→ℕ) (x : ℕ→A) :
    (∏ i : Fin 10,(chartVal x (slot i))^(e i))=∏ k : Fin (n+2),(chartVal x k)^(slotExp slot e k) := by
  symm
  calc
    _ = ∏ k : Fin (n+2), ∏ i ∈ Finset.univ.filter (fun i=>slot i=k),(chartVal x k)^(e i) := by
      apply Finset.prod_congr rfl
      intro k _
      exact (Finset.prod_pow_eq_pow_sum _ e _).symm
    _ = ∏ k : Fin (n+2), ∏ i ∈ Finset.univ.filter (fun i=>slot i=k),(chartVal x (slot i))^(e i) := by
      apply Finset.prod_congr rfl; intro k _
      apply Finset.prod_congr rfl; intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.prod_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ) (fun i _=>Finset.mem_univ (slot i)) _

theorem chart_eval_digits {A : Type*} [CommRing A] {n : ℕ} (slot : Fin 10→Fin (n+2)) (e : Fin 10→ℕ) (x : ℕ→A)
    (he : ∀ i,freeExp slot e i<32) :
    (∏ i : Fin 10,(chartVal x (slot i))^(e i)) = if slotExp slot e 0=0 then evalMKey x n 0 (encode31 n (freeExp slot e)) else 0 := by
  rw [chart_monomial_group,Fin.prod_univ_succ,Fin.prod_univ_succ,eval_encode31 x n 0 _ he]
  have hh (i : Fin n) : chartVal x i.succ.succ=x i.val := by
    simp [chartVal,Fin.val_succ,show i.val+1+1-2=i.val by omega]
  simp only [show chartVal x (0 : Fin (n+2))=0 by simp [chartVal],show chartVal x ((0 : Fin (n+1)).succ)=1 by simp [chartVal],hh,one_pow,one_mul,freeExp,Nat.zero_add]
  by_cases h : slotExp slot e 0=0 <;> simp [h,zero_pow]
#print axioms chart_eval_digits
def coeff31 (c : ℤ) : ℕ := (c % 31).toNat

theorem cast_coeff31 {A : Type*} [CommRing A] [CharP A 31] (c : ℤ) : (coeff31 c : A)=(c:A) := by
  have hn : 0≤c%31 := Int.emod_nonneg _ (by decide)
  have hcast : ((coeff31 c : ℕ):ℤ)=c%31 := Int.toNat_of_nonneg hn
  have h := congrArg (fun z : ℤ => (z:A)) (Int.mul_ediv_add_emod c 31)
  push_cast at h
  have hp : (31:A)=0 := CharP.cast_eq_zero A 31
  rw [hp,zero_mul,zero_add] at h
  rw [←hcast,Int.cast_natCast] at h
  exact h

def packedTerm {n : ℕ} (slot : Fin 10→Fin (n+2)) (t : Term) : List (ℕ×ℕ) :=
  if slotExp slot t.e 0=0 ∧ coeff31 t.c≠0 then [(encode31 n (freeExp slot t.e),coeff31 t.c)] else []
def packedRow {n : ℕ} (slot : Fin 10→Fin (n+2)) (ts : List Term) : List (ℕ×ℕ) := mergeAllMod 31 512 8 (ts.map (packedTerm slot))

theorem packedTerm_eval {A : Type*} [CommRing A] [CharP A 31] {n : ℕ}
    (slot : Fin 10→Fin (n+2)) (t : Term) (x : ℕ→A) (he : ∀ i,freeExp slot t.e i<32) :
    evalSPoly n x (packedTerm slot t)=termEval (chartVal x ∘ slot) t := by
  unfold termEval
  simp only [Function.comp_apply]
  rw [chart_eval_digits slot t.e x he]
  by_cases hz : slotExp slot t.e 0=0
  · by_cases hc : coeff31 t.c=0
    · have hc' : (t.c:A)=0 := by rw [←cast_coeff31 (A:=A) t.c,hc,Nat.cast_zero]
      simp [packedTerm,hz,hc,hc',evalSPoly]
    · simp [packedTerm,hz,hc,evalSPoly,cast_coeff31]
  · simp [packedTerm,hz,evalSPoly]

theorem packedRow_eval {A : Type*} [CommRing A] [CharP A 31] {n : ℕ}
    (slot : Fin 10→Fin (n+2)) (ts : List Term) (x : ℕ→A) (he : ∀ t∈ts,∀ i,freeExp slot t.e i<32) :
    evalSPoly n x (packedRow slot ts)=evalTerms ts (chartVal x ∘ slot) := by
  have hp : ((31:ℕ):A)=0 := CharP.cast_eq_zero A 31
  unfold packedRow evalTerms
  rw [evalSPoly_mergeAllMod hp n 512 x,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact packedTerm_eval slot t x (he t ht)

def digitCheck {n : ℕ} (slot : Fin 10→Fin (n+2)) (ts : List Term) : Bool := ts.all (fun t=>decide (∀ i,freeExp slot t.e i<32))
theorem digitCheck_sound {n : ℕ} (slot : Fin 10→Fin (n+2)) (ts : List Term) (h : digitCheck slot ts=true) : ∀ t∈ts,∀ i,freeExp slot t.e i<32 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

def scaledArchive : List (ℕ×ℕ) → List (ℕ×ℕ)
  | [] => []
  | (k,c)::xs => if (19*c)%31=0 then scaledArchive xs else (k,(19*c)%31)::scaledArchive xs

theorem scaledArchive_eval {A : Type*} [CommRing A] [CharP A 31] (n : ℕ) (x : ℕ→A) (xs : List (ℕ×ℕ)) :
    evalSPoly n x (scaledArchive xs)=(81:A)*evalSPoly n x xs := by
  have hp : (31:A)=0 := CharP.cast_eq_zero A 31
  have h81 : (81:A)=(19:A) := by linear_combination 2*hp
  rw [h81]
  induction xs with
  | nil => simp [scaledArchive,evalSPoly]
  | cons t xs ih =>
    obtain ⟨k,c⟩:=t
    have hcast : (((19*c)%31:ℕ):A)=(19:A)*(c:A) := by rw [nat_mod_cast_eq hp,Nat.cast_mul]; norm_num
    by_cases h : (19*c)%31=0
    · have hh : (19:A)*(c:A)=0 := by rw [←hcast,h,Nat.cast_zero]
      simp only [scaledArchive,h,ite_true,ih,evalSPoly,mul_add,←mul_assoc,hh,zero_mul,zero_add]
    · simp only [scaledArchive,h,ite_false,evalSPoly,hcast,ih]; ring

theorem packed_archive_zero {A : Type*} [CommRing A] [Nontrivial A] [CharP A 31] {n : ℕ}
    (slot : Fin 10→Fin (n+2)) (ts : List Term) (x : ℕ→A) (raw : List (ℕ×ℕ))
    (he : digitCheck slot ts=true) (hm : packedRow slot ts=scaledArchive raw) (hz : evalTerms ts (chartVal x ∘ slot)=0) : evalSPoly n x raw=0 := by
  have h:=packedRow_eval slot ts x (digitCheck_sound slot ts he)
  rw [hm,scaledArchive_eval,hz] at h
  have hp : (31:A)=0 := CharP.cast_eq_zero A 31
  linear_combination 18*h -47*evalSPoly n x raw*hp

#print axioms packed_archive_zero
end
end MultiplicationBudget.BReflection.Ninth
