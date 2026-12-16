import ParityRayMono

/-! Truncated progression evaluator. No paired-site enumeration and
no external arithmetic witnesses; the only evaluation routine uses ℕ. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

def cutN (x b l : ℕ) := l - (l - (x+b-1)/b)

def ramp2 (x b l : ℕ) :=
  let q := cutN x b l
  q * (2*x - b*(q-1))

private theorem cut_iff (x b l j : ℕ) (hb : 0 < b) :
    j < cutN x b l ↔ j < l ∧ j*b < x := by
  have hd := Nat.div_lt_iff_lt_mul hb (x:=x+b-1) (y:=j+1)
  rw [Nat.add_mul,one_mul] at hd
  unfold cutN;omega

private theorem ap (x b : ℕ) (n : ℕ) :
    2*(∑ j ∈ range n, ((x:ℤ) - b*j)) = (n:ℤ)*(2*x-b*((n:ℤ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih];push_cast;ring

theorem ramp_ok (x b l : ℕ) (hb : 0 < b) :
    2*(∑ j ∈ range l, max ((x:ℤ) - b*j) 0) = ↑(ramp2 x b l) := by
  let q := cutN x b l
  have hq : q ≤ l := Nat.sub_le .. 
  have hx : ∑ j ∈ range q, max ((x:ℤ)-b*j) 0 =
      ∑ j ∈ range l, max ((x:ℤ)-b*j) 0 := by
    apply sum_subset (range_mono hq)
    intro j hj hj'
    have ht : x ≤ j*b := le_of_not_gt fun h => hj'
      (mem_range.mpr ((cut_iff x b l j hb).mpr ⟨mem_range.mp hj,h⟩))
    rw [mul_comm] at ht
    exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast ht))
  have hh : ∑ j ∈ range q, max ((x:ℤ)-b*j) 0 =
      ∑ j ∈ range q, ((x:ℤ)-b*j) := by
    refine sum_congr rfl fun j hj => max_eq_left (sub_nonneg.mpr ?_)
    have ht := ((cut_iff x b l j hb).mp (mem_range.mp hj)).2.le
    rw [mul_comm] at ht
    exact_mod_cast ht
  rw [←hx,hh,ap]
  change _ = (↑(q*(2*x-b*(q-1))) : ℤ)
  by_cases h : q = 0
  · simp [h]
  have ht := ((cut_iff x b l (q-1) hb).mp (by change q-1 < q;omega)).2
  rw [mul_comm] at ht
  rw [Nat.cast_mul,Nat.cast_sub (by omega : b*(q-1) ≤ 2*x),Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
  norm_num

def rowH (x b t j : ℕ) : ℤ :=
  let y := max ((x:ℤ) - b*j) 0
  (if j < t then y else 0) - (if t < j then y else 0)

theorem row_ok (x b t : ℕ) (hb : 0 < b) (ht : t < 828) :
    2*(∑ j ∈ range 828, rowH x b t j) =
      (ramp2 x b t:ℤ) + ramp2 x b (t+1) - ramp2 x b 828 := by
  let f := fun j : ℕ => max ((x:ℤ)-b*j) 0
  have hp (l : ℕ) (hl : l ≤ 828) :
      (∑ j ∈ range 828, if j < l then f j else 0) = ∑ j ∈ range l, f j := by
    rw [←sum_filter, show {j ∈ range 828 | j < l} = range l by
      ext; simp only [mem_filter,mem_range];omega]
  have he (j : ℕ) : rowH x b t j = (if j < t then f j else 0) +
      (if j < t+1 then f j else 0) - f j := by
    change (if j < t then f j else 0) - (if t < j then f j else 0) = _
    split_ifs <;> omega
  simp_rw [he,sum_sub_distrib,sum_add_distrib]
  rw [hp t ht.le,hp (t+1) ht,mul_sub,mul_add]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (ramp_ok x b t hb) (ramp_ok x b (t+1) hb))
    (ramp_ok x b 828 hb)

def rowP (pos : Bool) (w b a i : ℕ) :=
  let t := if pos then 826-i else i+1
  let x := w+a*(826-i)
  ramp2 x b t + ramp2 x b (t+1)
def rowN (w b a i : ℕ) := ramp2 (w+a*(826-i)) b 828

def total (f : ℕ → ℕ) (l : ℕ) := ((List.range l).map f).sum

def fast (pos : Bool) (w b a : ℕ) : ℤ :=
  let v := (total (rowP pos w b a) 827:ℤ) - total (rowN w b a) 827
  if pos then v else -v

private theorem total_ok (f : ℕ → ℕ) (l : ℕ) :
    (total f l:ℤ) = ∑ i ∈ range l, (f i:ℤ) := by
  unfold total
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range,Nat.cast_sum]

theorem fast_ok (pos : Bool) (w b a : ℕ) (hb : 0 < b) :
    2 * deficit (if pos then (w:ℤ)-827*b else (w:ℤ))
      (if pos then (b:ℤ) else -(b:ℤ)) a = fast pos w b a := by
  unfold deficit fast
  dsimp only
  rw [total_ok,total_ok,←sum_sub_distrib,mul_sum]
  cases pos
  · simp only [Bool.false_eq_true,if_false,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have he (j : ℕ) : signedH w (-(b:ℤ)) a j (i+1) =
        -rowH (w+a*(826-i)) b (i+1) j := by
      rw [rowH,signedH]
      have hx : posH w (-(b:ℤ)) a j (i+1) =
          max ((↑(w+a*(826-i)):ℤ)-b*j) 0 := by
        rw [posH,Nat.cast_add w,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 826)]
        push_cast;congr 1;ring
      rw [hx];ring
    simp_rw [he]
    rw [sum_neg_distrib,mul_neg,row_ok _ _ _ hb (by omega)]
    simp [rowP,rowN]
  · simp only [if_true]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← sum_range_reflect (fun j => signedH ((w:ℤ)-827*b) b a j (i+1)) 828]
    have he (j : ℕ) (hj : j ∈ range 828) :
        signedH ((w:ℤ)-827*b) b a (828-1-j) (i+1) =
          rowH (w+a*(826-i)) b (826-i) j := by
      have hj' := mem_range.mp hj
      have hx : posH ((w:ℤ)-827*b) b a (828-1-j) (i+1) =
          max ((↑(w+a*(826-i)):ℤ)-b*j) 0 := by
        rw [posH,Nat.cast_add w,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 826),
          Nat.cast_sub (by omega : j ≤ 828-1)]
        push_cast;norm_num;congr 1;ring
      simp only [rowH,signedH,hx,show i+1 < 828-1-j ↔ j < 826-i from by omega,
        show 828-1-j < i+1 ↔ 826-i < j from by omega]
    rw [sum_congr rfl he,row_ok _ _ _ hb (by omega)]
    simp [rowP,rowN]

#print axioms ramp_ok
#print axioms fast_ok
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem trial : fast true 2729 12 5 = 1524110258 := by decide +kernel
#print axioms trial
end MAIS.CoinLine.ParityIsolation.Select
