import CubicBits.AllRows

namespace CubicBits

def trial (n : Nat) : Bool :=
  (List.range 541).all (fun d => d<2 || n%d != 0)

theorem primes :
    [4931,5801,291103].all trial ∧ 291103 < 540^2 ∧
    4931-1=2*5*17*29 ∧ 5801-1=2^3*5^2*29 ∧ 291103-1=29*10038 := by
  decide +kernel

theorem roots :
    [2,5,17,29].all (fun d => 6^(4930/d)%4931 != 1) ∧
    [2,5,29].all (fun d => 3^(5800/d)%5801 != 1) ∧
    phase^29%aux=1 ∧ 1<phase ∧ phase<aux ∧ 2*145551=aux-1 := by
  decide +kernel

def images (p : Nat) (v : List Nat) : Bool :=
  v.length == 6 && v.eraseDups.length == 6 &&
  v.all (fun t => 1 < t && t<p &&
    (t==3 || t==p-2 || 3*t%p==1 || 2*t%p==p-1 || 2*t%p==3 || 3*t%p==2))

theorem image_lists : images 4931 sampleA ∧ images 5801 sampleB := by
  decide +kernel

def slotNZ (v i : Nat) : Nat := (((v ^^^ i)+32767) &&& 32768) >>> 15

theorem per_slot : (List.range 93).all (fun v =>
    (List.range 29).all fun i => slotNZ v i == (if v==i then 0 else 1)) := by
  decide +kernel

theorem all_digits (v i : Nat) (hv : v < 2353) (hi : i < 29) :
    oneSlot v=v%29 ∧ slotNZ (v%29) i = (if v%29=i then 0 else 1) ∧
    slotNZ (v%29+64) i = 1 := by
  have h := List.all_eq_true.mp slotReduction v (List.mem_range.mpr hv)
  have r := List.all_eq_true.mp per_slot (v%29) (List.mem_range.mpr (by omega))
  have m := List.all_eq_true.mp per_slot (v%29+64) (List.mem_range.mpr (by omega))
  have l := List.all_eq_true.mp r i (List.mem_range.mpr hi)
  have k := List.all_eq_true.mp m i (List.mem_range.mpr hi)
  have z : v%29+64 ≠ i := by omega
  exact ⟨beq_iff_eq.mp h, by simpa using l, by simpa [z] using k⟩

end CubicBits
