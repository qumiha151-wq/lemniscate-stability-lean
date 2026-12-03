import SolitonClassification.AxisJointSteps

namespace ClosedSimilarity.AxisReturn.PackedDigits

/-- Low-order first, with arbitrary signed integer digits. -/
def pack (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: tail => a + base * pack base tail

def coeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: tail, n + 1 => coeff tail n

def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: plus xs ys

def conv : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: xs, ys => plus (ys.map (a * ·)) (0 :: conv xs ys)

lemma pack_plus (base : ℤ) (xs ys : List ℤ) :
    pack base (plus xs ys) = pack base xs + pack base ys := by
  induction xs generalizing ys with
  | nil => simp [plus, pack]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus, pack]
    | cons b ys => simp only [plus, pack, ih]; ring

lemma pack_scale (base a : ℤ) (xs : List ℤ) :
    pack base (xs.map (a * ·)) = a * pack base xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp only [List.map_cons, pack, ih]; ring

lemma pack_conv (base : ℤ) (xs ys : List ℤ) :
    pack base (conv xs ys) = pack base xs * pack base ys := by
  induction xs with
  | nil => simp [conv, pack]
  | cons a xs ih => simp only [conv, pack_plus, pack_scale, pack, ih]; ring

lemma coeff_plus (xs ys : List ℤ) (n : ℕ) :
    coeff (plus xs ys) n = coeff xs n + coeff ys n := by
  induction xs generalizing ys n with
  | nil => simp [plus, coeff]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus, coeff]
    | cons b ys => cases n <;> simp [plus, coeff, ih]

lemma coeff_scale (a : ℤ) (xs : List ℤ) (n : ℕ) :
    coeff (xs.map (a * ·)) n = a * coeff xs n := by
  induction xs generalizing n with
  | nil => simp [coeff]
  | cons x xs ih => cases n <;> simp [coeff, ih]

lemma coeff_conv (xs ys : List ℤ) (n : ℕ) :
    coeff (conv xs ys) n =
      ∑ i ∈ Finset.range (n+1), coeff xs i * coeff ys (n-i) := by
  induction xs generalizing n with
  | nil => simp [conv, coeff]
  | cons a xs ih =>
    cases n with
    | zero => simp [conv, coeff_plus, coeff_scale, coeff]
    | succ n =>
      rw [Finset.sum_range_succ', conv, coeff_plus, coeff_scale]
      simp only [coeff, Nat.add_sub_add_right, Nat.sub_zero, ih]
      ring

def Bounded (size : ℤ) (xs : List ℤ) : Prop := ∀ a ∈ xs, |a| ≤ size

lemma bounded_coeff {xs : List ℤ} {size : ℤ} (hs : 0 ≤ size)
    (hx : Bounded size xs) (n : ℕ) : |coeff xs n| ≤ size := by
  induction xs generalizing n with
  | nil => simpa [coeff] using hs
  | cons x xs ih =>
    cases n with
    | zero => exact hx x (by simp)
    | succ n => exact ih (fun a ha => hx a (List.mem_cons_of_mem x ha)) n

lemma coeff_abs_conv {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {xs ys : List ℤ} (hx : Bounded A xs) (hy : Bounded B ys) (n : ℕ) :
    |coeff (conv xs ys) n| ≤ (xs.length : ℤ) * A * B := by
  induction xs generalizing n with
  | nil => simp [conv, coeff]
  | cons x xs ih =>
    have ht : Bounded A xs := fun a ha => hx a (List.mem_cons_of_mem x ha)
    have hfirst : |x * coeff ys n| ≤ A*B := by
      rw [abs_mul]
      exact mul_le_mul (hx x (by simp)) (bounded_coeff hB hy n) (abs_nonneg _) hA
    have htail : |coeff (0 :: conv xs ys) n| ≤ (xs.length : ℤ)*A*B := by
      cases n with
      | zero => simp only [coeff, abs_zero]; positivity
      | succ n => exact ih ht n
    rw [conv, coeff_plus, coeff_scale]
    calc
      _ ≤ |x * coeff ys n| + |coeff (0 :: conv xs ys) n| := abs_add_le _ _
      _ ≤ A*B + (xs.length : ℤ)*A*B := add_le_add hfirst htail
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Balanced digits in the base 2H, with the representative in [-H,H). -/
def digit (H t : ℤ) : ℤ := (t+H) % (2*H) - H
def tail (H t : ℤ) : ℤ := (t+H) / (2*H)

def read (H : ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => digit H t
  | n+1 => read H (tail H t) n

lemma split_balanced {H a p : ℤ} (h : |a| < H) :
    digit H (a+2*H*p) = a ∧ tail H (a+2*H*p) = p := by
  obtain ⟨hneg,hpos⟩ := abs_lt.mp h
  have hH : 0 < 2*H := by omega
  have h0 : 0 ≤ a+H := by omega
  have h1 : a+H < 2*H := by omega
  have he : a+2*H*p+H = a+H + p*(2*H) := by ring
  simp [digit, tail, he, Int.add_mul_ediv_right, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt h0 h1, Int.ediv_eq_zero_of_lt h0 h1, hH.ne']

lemma read_pack {H : ℤ} {xs : List ℤ} (h : ∀ n, |coeff xs n| < H) (n : ℕ) :
    read H (pack (2*H) xs) n = coeff xs n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa [pack, coeff, read] using (split_balanced (p:=0) (h 0)).1
    | cons a xs => exact (split_balanced (p:=pack (2*H) xs) (h 0)).1
  | succ n ih =>
    cases xs with
    | nil =>
      have hs : tail H 0 = 0 := by
        simpa [coeff] using (split_balanced (p:=0) (h 0)).2
      simpa [pack, coeff, read, hs] using ih (xs:=[]) h
    | cons a xs =>
      have ha : |a| < H := h 0
      rw [read, pack, (split_balanced (p:=pack (2*H) xs) ha).2]
      exact ih (fun k => h (k+1))

/-- A single integer multiplication recovers every signed convolution coefficient.
The purely scalar inequality controls all carries, including the tail beyond n. -/
theorem read_product {H A B : ℤ} {xs ys : List ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : Bounded A xs) (hy : Bounded B ys)
    (hH : (xs.length : ℤ)*A*B < H) (n : ℕ) :
    read H (pack (2*H) xs * pack (2*H) ys) n =
      ∑ i ∈ Finset.range (n+1), coeff xs i * coeff ys (n-i) := by
  rw [← pack_conv, ← coeff_conv]
  exact read_pack (fun i => lt_of_le_of_lt (coeff_abs_conv hA hB hx hy i) hH) n

#print axioms read_product
end ClosedSimilarity.AxisReturn.PackedDigits
