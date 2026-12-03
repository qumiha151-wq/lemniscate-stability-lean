import SolitonClassification.AxisPackedDigits

namespace ClosedSimilarity.AxisReturn.PackedDigits

def mag (xs : List ℤ) := xs.map abs

lemma coeff_mag (xs : List ℤ) (n : ℕ) : coeff (mag xs) n = |coeff xs n| := by
  induction xs generalizing n with
  | nil => simp [mag, coeff]
  | cons x xs ih => cases n <;> simp [mag, coeff, ← ih]

lemma bounded_mag {A : ℤ} {xs : List ℤ} (hx : Bounded A xs) :
    Bounded A (mag xs) := by
  intro u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  simpa only [abs_abs] using hx a ha

def radiusSeries (a r b s : List ℤ) : List ℤ :=
  plus (conv (mag a) s) (plus (conv r (mag b)) (conv r s))

def radiusValue (base : ℤ) (a r b s : List ℤ) : ℤ :=
  (pack base (mag a) + pack base r) * (pack base (mag b) + pack base s) -
    pack base (mag a) * pack base (mag b)

lemma pack_radius (base : ℤ) (a r b s : List ℤ) :
    pack base (radiusSeries a r b s) = radiusValue base a r b s := by
  simp only [radiusSeries, radiusValue, pack_plus, pack_conv]
  ring

lemma coeff_radius (a r b s : List ℤ) (n : ℕ) :
    coeff (radiusSeries a r b s) n =
      ∑ i ∈ Finset.range (n+1), (|coeff a i| * coeff s (n-i) +
        coeff r i * |coeff b (n-i)| + coeff r i * coeff s (n-i)) := by
  simp only [radiusSeries, coeff_plus, coeff_conv, coeff_mag, Finset.sum_add_distrib]
  ring

lemma radius_abs {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) {a r b s : List ℤ}
    (ha : Bounded A a) (hr : Bounded A r) (hb : Bounded B b) (hs : Bounded B s)
    (hlen : r.length = a.length) (n : ℕ) :
    |coeff (radiusSeries a r b s) n| ≤ 3*(a.length : ℤ)*A*B := by
  have h1 := coeff_abs_conv hA hB (bounded_mag ha) hs n
  have h2 := coeff_abs_conv hA hB hr (bounded_mag hb) n
  have h3 := coeff_abs_conv hA hB hr hs n
  simp only [mag, List.length_map, hlen] at h1 h2 h3
  rw [radiusSeries, coeff_plus, coeff_plus]
  refine (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)) |>.trans ?_)
  ring_nf
  rfl

lemma read_radius {H A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) {a r b s : List ℤ}
    (ha : Bounded A a) (hr : Bounded A r) (hb : Bounded B b) (hs : Bounded B s)
    (hlen : r.length = a.length) (hH : 3*(a.length : ℤ)*A*B < H) (n : ℕ) :
    read H (radiusValue (2*H) a r b s) n =
      ∑ i ∈ Finset.range (n+1), (|coeff a i| * coeff s (n-i) +
        coeff r i * |coeff b (n-i)| + coeff r i * coeff s (n-i)) := by
  rw [← pack_radius, ← coeff_radius]
  exact read_pack (fun i => lt_of_le_of_lt (radius_abs hA hB ha hr hb hs hlen i) hH) n

lemma product_ball {x y a b r s : ℝ} (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) :
    |x*y - a*b| ≤ |a| * s + r * |b| + r*s := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  rw [show x*y-a*b = (a*(y-b) + (x-a)*b) + (x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hr

/-- The three packed products for the signed center and nonnegative radius
bound the convolution of arbitrary real coefficient sequences in the input boxes. -/
theorem ball_product {H A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) {a r b s : List ℤ}
    (ha : Bounded A a) (hr : Bounded A r) (hb : Bounded B b) (hs : Bounded B s)
    (hlen : r.length = a.length) (hH : 3*(a.length : ℤ)*A*B < H) (n : ℕ)
    {x y : ℕ → ℝ} (hx : ∀ j ≤ n, |x j - (coeff a j : ℝ)| ≤ (coeff r j : ℝ))
    (hy : ∀ j ≤ n, |y j - (coeff b j : ℝ)| ≤ (coeff s j : ℝ)) :
    |(∑ i ∈ Finset.range (n+1), x i*y (n-i)) -
      (read H (pack (2*H) a * pack (2*H) b) n : ℝ)| ≤
        (read H (radiusValue (2*H) a r b s) n : ℝ) := by
  have h0 : 0 ≤ (a.length : ℤ)*A*B := by positivity
  have hc : (a.length : ℤ)*A*B < H := lt_of_le_of_lt (by linarith) hH
  rw [read_product hA hB ha hb hc, read_radius hA hB ha hr hb hs hlen hH]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact product_ball (hx i (by omega)) (hy (n-i) (by omega))

#print axioms ball_product
end ClosedSimilarity.AxisReturn.PackedDigits
