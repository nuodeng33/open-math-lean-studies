import CubicBits.TraceTest

namespace CubicBits

def elems (x : Row) : List Nat := [x.1,x.2.1,x.2.2.1,x.2.2.2]

def place (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::as => if x ≤ a then x::a::as else a::place x as

theorem placed (x : Nat) (ls : List Nat) : (place x ls).Perm (x::ls) := by
  induction ls with
  | nil => exact .refl _
  | cons a as ih =>
    simp only [place]
    split
    · exact .refl _
    · exact (ih.cons a).trans (.swap x a as)

theorem sorted_perm (ls : List Nat) : (ls.foldr place []).Perm ls := by
  induction ls with
  | nil => exact .refl _
  | cons a as ih => exact (placed a _).trans (ih.cons _)

def shifted (x : Row) (k : Nat) := (elems x).map (fun a => k*a%29)

def represented (x : Row) : Bool :=
  (elems x).any fun a =>
    let k := a^27%29
    let out := (shifted x k).foldr place []
    0 < k && normalForms.any (fun y => elems y == out)

def reduceAt (a : Nat) : Bool :=
  (List.range 29).all fun b => (List.range 29).all fun c =>
    let d := last a b c
    if 0 < a && a ≤ b && b ≤ c && c ≤ d then represented (a,b,c,d) else true

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain1 : [0,1].all reduceAt = true := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain2 : [2,3].all reduceAt = true := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain3 : [4,5,6].all reduceAt = true := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain4 : [7,8,9,10].all reduceAt = true := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain5 : [11,12,13,14].all reduceAt = true := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem domain6 : (List.range' 15 14).all reduceAt = true := by decide +kernel

theorem list_full : (List.range 29).all reduceAt = true := by
  rw [show List.range 29 = [0,1] ++ [2,3] ++ [4,5,6] ++ [7,8,9,10] ++ [11,12,13,14] ++ (List.range' 15 14) by decide]
  simp only [List.all_append,domain1,domain2,domain3,domain4,domain5,domain6,Bool.true_and]

theorem normalized {x : Row} (hx : admissible x) : represented x := by
  rcases x with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd,hq,hs⟩ := hx
  have allb := List.all_eq_true.mp list_full a (List.mem_range.mpr (by omega))
  have allc := List.all_eq_true.mp allb b (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp allc c (List.mem_range.mpr (by omega))
  simpa only [last_of_sum hs hq,ha,hb,hc,hd,decide_true,Bool.true_and,ite_true] using h

theorem all_rows {x : Row} (hx : admissible x) :
    ∃ k y, 0 < k ∧ k < 29 ∧ (elems y).Perm (shifted x k) ∧ fruit y = true := by
  obtain ⟨a,_,h⟩ := List.any_eq_true.mp (normalized hx)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hy⟩ := h
  obtain ⟨y,hf,h⟩ := List.any_eq_true.mp hy
  refine ⟨a^27%29,y,hk,Nat.mod_lt _ (by decide),?_, List.all_eq_true.mp trace_checked _ hf⟩
  rw [beq_iff_eq.mp h]
  exact sorted_perm _

theorem individual {x : Row} (h : fruit x) {t u : Nat} (ht : t ∈ sampleA) (hu : u ∈ sampleB) :
    packet 4931 A t x ≠ 0 ∧ packet 5801 B u x ≠ 0 ∧
    packet 4931 A t x ≠ packet 5801 B u x := by
  simp only [fruit, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hm := List.mem_map_of_mem ht (f := fun t => packet 4931 A t x)
  have hn := List.mem_map_of_mem hu (f := fun u => packet 5801 B u x)
  have hd := List.all_eq_true.mp h.2 _ hm
  simp only [Bool.not_eq_true'] at hd
  have hma := List.contains_iff_mem.mpr hm
  have hna := List.contains_iff_mem.mpr hn
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [e, h.1.1] at hma
    exact (by decide : false ≠ true) hma
  · intro e
    rw [e, h.1.2] at hna
    exact (by decide : false ≠ true) hna
  · intro e
    rw [e, hna] at hd
    exact (by decide : true ≠ false) hd

theorem all_comparisons {x : Row} (hx : admissible x) :
    ∃ k y, 0 < k ∧ k < 29 ∧ (elems y).Perm (shifted x k) ∧
      ∀ t ∈ sampleA, ∀ u ∈ sampleB,
        packet 4931 A t y ≠ 0 ∧ packet 5801 B u y ≠ 0 ∧
        packet 4931 A t y ≠ packet 5801 B u y := by
  obtain ⟨k,y,hk,hl,hp,ht⟩ := all_rows hx
  exact ⟨k,y,hk,hl,hp,fun _ ha _ hb => individual ht ha hb⟩

end CubicBits
