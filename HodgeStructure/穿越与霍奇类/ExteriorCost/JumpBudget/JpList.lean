import JpPass

noncomputable section

open Finset Classical
namespace Jump

structure Stamp (d cap : ℕ) where
  p : ℕ
  a : G
  dir : Bool
  prime : p.Prime
  dvd : p ∣ d
  limit : p < cap
  base : d • a = 0

namespace Stamp

variable {d cap : ℕ}

def tag (s : Stamp d cap) : E := if s.dir then dist s.p s.a else -dist s.p s.a

def price (s : Stamp d cap) : ℕ := s.p - 1

def flip (s : Stamp d cap) : Stamp d cap := {s with dir := !s.dir}

theorem flip_tag (s : Stamp d cap) : s.flip.tag = -s.tag := by
  unfold tag flip
  cases s.dir <;> simp

theorem reverse (l : List (Stamp d cap)) :
    ((l.map flip).map price).sum = (l.map price).sum ∧
    ((l.map flip).map tag).sum = -(l.map tag).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    simp only [List.map_cons,List.sum_cons,ih.1,ih.2,flip_tag,neg_add]
    exact ⟨rfl,trivial⟩

theorem allowed (s : Stamp d cap) {u : G} (h : u ∈ K s.p) :
    d • (s.a + u) = 0 := by
  rw [smul_add,s.base,zero_add]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((memK s.prime.pos).mp h)).trans s.dvd)

end Stamp

theorem unpack {d cap N : ℕ} {x : E} (h : Fill d cap N x) :
    ∃ l : List (Stamp d cap), (l.map Stamp.price).sum ≤ N ∧
      (l.map Stamp.tag).sum = x := by
  induction h with
  | zero => exact ⟨[], by simp⟩
  | @atom p a pp dv lim base =>
    exact ⟨[⟨p,a,true,pp,dv,lim,base⟩],by simp [Stamp.price,Stamp.tag]⟩
  | plus _ _ ih ig =>
    obtain ⟨l,hl,le⟩ := ih
    obtain ⟨k,hk,ke⟩ := ig
    exact ⟨l++k,by simpa using Nat.add_le_add hl hk,by simp [le,ke]⟩
  | neg _ ih =>
    obtain ⟨l,hl,le⟩ := ih
    exact ⟨l.map Stamp.flip,by rw [(Stamp.reverse l).1];exact hl,by rw [(Stamp.reverse l).2,le]⟩
  | inc _ bound ih =>
    obtain ⟨l,hl,le⟩ := ih
    exact ⟨l,hl.trans bound,le⟩

end Jump
