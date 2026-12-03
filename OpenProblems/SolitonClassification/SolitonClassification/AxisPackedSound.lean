import SolitonClassification.AxisPackedRecursion

namespace ClosedSimilarity.AxisReturn.PackedDigits
open SolitonClassification.Rotating
set_option maxHeartbeats 1000000

namespace Series

def Holds (a : Series) (n : ℕ) (x : ℝ) : Prop :=
  |x - (coeff a.c n : ℝ)| ≤ (coeff a.r n : ℝ)

lemma of_bound {a : Series} {A : ℤ} {N : ℕ} (h : a.bound A N) :
    a.c.length = N ∧ a.r.length = N ∧ Bounded A a.c ∧ Bounded A a.r := by
  simp only [Series.bound, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  intro x hx
  obtain ⟨h0,h1⟩ := h.2 x hx
  simpa only [abs_of_nonneg h0] using h1

lemma add_holds {a b : Series} {n : ℕ} {x y : ℝ} (hx : a.Holds n x) (hy : b.Holds n y) :
    (a.add b).Holds n (x+y) := by
  simp only [Holds, add, coeff_plus, Int.cast_add] at hx hy ⊢
  rw [show x+y-((coeff a.c n:ℝ)+(coeff b.c n:ℝ)) = (x-coeff a.c n)+(y-coeff b.c n) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma scale_holds {a : Series} {n : ℕ} {x : ℝ} (d : ℤ) (hx : a.Holds n x) :
    (a.scale d).Holds n (d*x) := by
  simp only [Holds, scale, coeff_scale, Int.cast_mul, Int.cast_abs] at hx ⊢
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

lemma mul_holds {a b : Series} {H A : ℤ} {N n m₁ m₂ : ℕ} (hA : 0 ≤ A)
    (ha : a.bound A m₁) (hb : b.bound A m₂) (hm : m₁ ≤ N+1)
    (hB : 3*((N:ℤ)+1)*A*A < H) (hn : n < N)
    {x y : ℕ → ℝ} (hx : ∀ j ≤ n, a.Holds j (x j)) (hy : ∀ j ≤ n, b.Holds j (y j)) :
    (a.mul H N b).Holds n (realConvolution x y n) := by
  obtain ⟨hc₁,hr₁,ac,ar⟩ := of_bound ha
  obtain ⟨_,_,bc,br⟩ := of_bound hb
  have hm' : (a.c.length : ℤ) ≤ N+1 := by exact_mod_cast hc₁ ▸ hm
  have hh : 3*(a.c.length : ℤ)*A*A < H :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (by norm_num)) hA) hA) hB
  simp only [Holds, mul, coeff_decode hn, realConvolution,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact ball_product hA hA ac ar bc br (hr₁.trans hc₁.symm) hh n hx hy

lemma loop_spec {square : Bool} {den : ℤ} {c r u v : List ℤ} {k N j : ℕ}
    (ok : loop square den c r u v k N) (hj : j<N) :
    let d := if square then den else den*(k+j:ℕ)
    |d*coeff c j - coeff u j| + coeff v j ≤ d*coeff r j := by
  induction N generalizing c r u v k j with
  | zero => omega
  | succ N ih =>
    rcases c with _|⟨x,xs⟩ <;> try simp [loop] at ok
    rcases r with _|⟨y,ys⟩ <;> try simp [loop] at ok
    rcases u with _|⟨a,as⟩ <;> try simp [loop] at ok
    rcases v with _|⟨b,bs⟩ <;> try simp [loop] at ok
    try simp only [loop, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases j with
    | zero => cases square <;> simpa only [coeff, Nat.add_zero, Bool.false_eq_true, if_false,
        if_true] using ok.1
    | succ j =>
      have h := ih ok.2 (j:=j) (by omega)
      simpa only [coeff, Nat.succ_add, Nat.add_succ] using h

lemma coeff_tail (xs : List ℤ) (n : ℕ) : coeff xs.tail n = coeff xs (n+1) := by
  cases xs <;> rfl

lemma transfer {target rhs : Series} {d : ℤ} {j k : ℕ} {x y : ℝ} (hd : 0<d)
    (ok : |d*coeff target.c k - coeff rhs.c j| + coeff rhs.r j ≤ d*coeff target.r k)
    (hy : rhs.Holds j y) (eqn : d*x=y) : target.Holds k x := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hr : |(d:ℝ)*coeff target.c k - coeff rhs.c j| + coeff rhs.r j ≤ (d:ℝ)*coeff target.r k := by
    exact_mod_cast ok
  apply le_of_mul_le_mul_left (a:=(d:ℝ)) _ hd'
  change (d:ℝ) * |x-coeff target.c k| ≤ _
  rw [← abs_of_pos hd', ← abs_mul, mul_sub, abs_of_pos hd', eqn]
  apply (abs_sub_le y (coeff rhs.c j : ℝ) ((d:ℝ)*coeff target.c k)).trans
  rw [abs_sub_comm (coeff rhs.c j : ℝ)]
  calc
    _ ≤ (coeff rhs.r j:ℝ) + |(d:ℝ)*coeff target.c k - coeff rhs.c j| := add_le_add hy (le_refl _)
    _ ≤ _ := by simpa only [add_comm] using hr

lemma enclosed_derivative {target rhs : Series} {den : ℤ} {N j : ℕ} (hd : 0 < den)
    (ok : enclosed false den N target rhs) (hj : j < N) {x y : ℝ} (hy : rhs.Holds j y)
    (eqn : (den:ℝ)*(j+1)*x=y) : target.Holds (j+1) x := by
  have h := loop_spec (square:=false) (den:=den) (k:=1) (c:=target.c.tail) (r:=target.r.tail)
    (u:=rhs.c) (v:=rhs.r) ok hj
  simp only [Bool.false_eq_true, if_false, coeff_tail, Nat.one_add, Nat.cast_succ] at h
  apply transfer (d:=den*((j:ℤ)+1)) (by positivity) h hy
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] using eqn

lemma enclosed_square {target rhs : Series} {den : ℤ} {N j : ℕ} (hd : 0 < den)
    (ok : enclosed true den N target rhs) (hj : j < N) {x y : ℝ} (hy : rhs.Holds j y)
    (eqn : den*x=y) : target.Holds j x := by
  have h := loop_spec (square:=true) (den:=den) (k:=1) (c:=target.c) (r:=target.r)
    (u:=rhs.c) (v:=rhs.r) ok hj
  exact transfer hd h hy eqn

end Series
end ClosedSimilarity.AxisReturn.PackedDigits
