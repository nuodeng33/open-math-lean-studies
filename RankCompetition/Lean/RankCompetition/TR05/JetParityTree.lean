module

public import RankCompetition.TR05.JetEdgeTree

/-!
The exact balance case with bounded middle dimension. Both auxiliary axes and all tested ranks are quantified.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge.Balance

open Twin.Test (height prod upper)

def flag (a b c t : ℕ) :=
  (a==3 && b==3 && c==6 && t==5) || (a==5 && b==5 && c==12 && t==13)

def run (a b c k : ℕ) : List ℕ → ℕ → Bool
  | [], t => (k==a && decide (4≤b) && decide (2≤t) && decide (t≤(a*b+1)/2)) ||
    (k==1 && flag a b c t)
  | j::l,t =>
    decide (2 ≤ t/j) &&
    decide (upper t j*(height l+(a+b+c-3)-1)+t+prod l*k ≤ prod l*(a*b*c)) &&
    run a b c k l (upper t j)

def localFit (a b : ℕ) (l : List ℕ) : Bool :=
  let c := a+b-2+height l
  let M := prod l*(a*b)
  let r := M/2
  decide (height l < 2) || decide (r+upper r c*(c-1) ≤ M) ||
    run a b c a l r || run a b c 1 l r

def search (a b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => tall a b l
  | m+1, u, l => tall a b l || (localFit a b l &&
      Twin.Check.each (fun i => search a b m (i+2) ((i+2)::l)) (u-1))

def small (lo k : ℕ) := Twin.Check.each
  (fun i => let b := lo+i; Twin.Check.each (fun j => search (j+2) b 12 (j+2) []) (b-1)) k

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem checked : small 2 9 = true := by decide +kernel

theorem first {a b : ℕ} (ha : 2≤a) (hab : a≤b) (hb : b≤10) :
    search a b 12 a []=true := by
  have h := Twin.Check.all checked (b-2) (by omega)
  rw [Nat.add_sub_of_le (ha.trans hab)] at h
  have hx := Twin.Check.all h (a-2) (by omega)
  rwa [Nat.sub_add_cancel ha] at hx

end RankCompetition.TR05.Jet.Edge.Balance
