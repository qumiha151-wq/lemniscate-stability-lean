import LengthGrowth.ActualFlow.JoinCutoff

/-! Affine rescaling of the whole moving interval. The physical length
is L + b. The reference coordinate x corresponds to s = stretch L b * x. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def stretch (L b : ℝ) : ℝ := 1 + b / L

/-- Coordinate velocity in units of the reference length, with d = b'. -/
def stretchRate (L b ω d x : ℝ) : ℝ := (d - ω * (b / L)) * x / (L + b)

/-- The evolution law for the physical endpoint is (L + b)' = -G. -/
def endRate (L b ω G x : ℝ) : ℝ := stretchRate L b ω (-G - ω) x

variable {L b c x : ℝ}

theorem stretch_mul (hL : 1 ≤ L) (b : ℝ) : stretch L b * L = L + b := by
  rw [stretch, add_mul, one_mul, div_mul_cancel₀ _ (zero_lt_one.trans_le hL).ne']

theorem stretch_sub (hL : 1 ≤ L) (b : ℝ) : |stretch L b - 1| = |b| / L := by
  rw [stretch, add_sub_cancel_left, abs_div, abs_of_pos (zero_lt_one.trans_le hL)]

theorem stretch_diff (hL : 1 ≤ L) (b c : ℝ) : |stretch L b - stretch L c| = |b-c| / L := by
  rw [stretch, stretch, add_sub_add_left_eq_sub, ← sub_div, abs_div,
    abs_of_pos (zero_lt_one.trans_le hL)]

theorem stretch_shift (hL : 1 ≤ L) (hx : x ∈ Icc 0 L) (b : ℝ) :
    |stretch L b * x - x| ≤ |b| := by
  rw [← sub_one_mul, abs_mul, stretch_sub hL, abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq
    (div_mul_cancel₀ _ (zero_lt_one.trans_le hL).ne')

theorem stretch_shift_diff (hL : 1 ≤ L) (hx : x ∈ Icc 0 L) (b c : ℝ) :
    |stretch L b * x - stretch L c * x| ≤ |b-c| := by
  rw [← sub_mul, abs_mul, stretch_diff hL, abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq
    (div_mul_cancel₀ _ (zero_lt_one.trans_le hL).ne')

theorem stretch_ge (hL : 1 ≤ L) (hb : |b| ≤ 1/2) : 1/2 ≤ stretch L b := by
  have h : |stretch L b - 1| ≤ 1/2 := by
    rw [stretch_sub hL]
    exact (div_le_self (abs_nonneg _) hL).trans hb
  linarith [(abs_le.mp h).1]

theorem stretch_le (hL : 1 ≤ L) (hb : |b| ≤ 1/2) : stretch L b ≤ 3/2 := by
  have h : |stretch L b - 1| ≤ 1/2 := by
    rw [stretch_sub hL]
    exact (div_le_self (abs_nonneg _) hL).trans hb
  linarith [(abs_le.mp h).2]

theorem stretch_pos (hL : 1 ≤ L) (hb : |b| ≤ 1/2) : 0 < stretch L b :=
  lt_of_lt_of_le (by norm_num) (stretch_ge hL hb)

theorem stretch_maps (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hx : x ∈ Icc 0 L) :
    stretch L b * x ∈ Icc 0 (L+b) :=
  ⟨mul_nonneg (stretch_pos hL hb).le hx.1,
    (mul_le_mul_of_nonneg_left hx.2 (stretch_pos hL hb).le).trans_eq (stretch_mul hL b)⟩

theorem stretch_inv_bound (hL : 1 ≤ L) (hb : |b| ≤ 1/2) : |(stretch L b)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (stretch_pos hL hb)), inv_le_iff_one_le_mul₀ (stretch_pos hL hb)]
  linarith [stretch_ge hL hb]

theorem stretch_inv_sub (hL : 1 ≤ L) (hb : |b| ≤ 1/2) :
    |(stretch L b)⁻¹ - 1| ≤ 2 * (|b|/L) := by
  have he : (stretch L b)⁻¹ - 1 = (stretch L b)⁻¹ * (1 - stretch L b) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ (stretch_pos hL hb).ne']
  rw [he, abs_mul, abs_sub_comm, stretch_sub hL]
  exact mul_le_mul_of_nonneg_right (stretch_inv_bound hL hb) (by positivity)

theorem stretch_inv_diff (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) :
    |(stretch L b)⁻¹ - (stretch L c)⁻¹| ≤ 4 * (|b-c|/L) := by
  have he : (stretch L b)⁻¹ - (stretch L c)⁻¹ =
      (stretch L b)⁻¹ * (stretch L c)⁻¹ * (stretch L c - stretch L b) := by
    have h₁ := (stretch_pos hL hb).ne'
    have h₂ := (stretch_pos hL hc).ne'
    field_simp
  rw [he, abs_mul, abs_mul, stretch_diff hL, abs_sub_comm c b]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul (stretch_inv_bound hL hb) (stretch_inv_bound hL hc)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem pow_factor {s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 2)
    (j : ℕ) (hj : j ≤ 4) : |s ^ j - t ^ j| ≤ |s-t| * 32 := by
  have hn : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hm : j - 1 ≤ 3 := Nat.sub_le_sub_right hj 1
  have hp : max |s| |t| ^ (j-1) ≤ (2:ℝ)^3 :=
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le hs ht) _).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  refine (abs_pow_sub_pow_le s t j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul hn hp (by positivity) (by norm_num)).trans (by norm_num)) (abs_nonneg _)

theorem stretch_pow_diff (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (j : ℕ) (hj : j ≤ 4) :
    |(stretch L b)⁻¹ ^ j - 1| ≤ 64 * (|b|/L) := by
  have h := pow_factor (stretch_inv_bound hL hb) (by norm_num : |(1 : ℝ)| ≤ 2) j hj
  rw [one_pow] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (stretch_inv_sub hL hb)
    (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring))

theorem stretch_pow_lip (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (j : ℕ) (hj : j ≤ 4) :
    |(stretch L b)⁻¹ ^ j - (stretch L c)⁻¹ ^ j| ≤ 128 * (|b-c|/L) :=
  (pow_factor (stretch_inv_bound hL hb) (stretch_inv_bound hL hc) j hj).trans
    ((mul_le_mul_of_nonneg_right (stretch_inv_diff hL hb hc)
      (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring))

theorem stretchRate_form (hL : 1 ≤ L) (b ω d x : ℝ) :
    stretchRate L b ω d x = (d - ω*(b/L)) * (stretch L b)⁻¹ * (x/L) := by
  rw [stretchRate, ← stretch_mul hL b, div_eq_mul_inv, mul_inv, div_eq_mul_inv x]
  ring

theorem stretchRate_bound (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hx : x ∈ Icc 0 L) (ω d : ℝ) :
    |stretchRate L b ω d x| ≤ 2 * (|d| + |ω| * (|b|/L)) := by
  have hp := zero_lt_one.trans_le hL
  rw [stretchRate_form hL, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hx.1 hp.le), mul_comm 2]
  refine (mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hx.2)).trans ?_
  apply mul_le_mul _ (stretch_inv_bound hL hb) (abs_nonneg _) (by positivity)
  simpa only [abs_mul, abs_div, abs_of_pos hp] using abs_sub d (ω * (b/L))

theorem endRate_bound (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hx : x ∈ Icc 0 L) (ω G : ℝ) :
    |endRate L b ω G x| ≤ 2 * (|G+ω| + |ω| * (|b|/L)) := by
  simpa only [endRate, show -G - ω = -(G+ω) by ring, abs_neg] using
    stretchRate_bound hL hb hx ω (-G-ω)

/-- After substitution of the endpoint equation, the reference speed
contributes a term independent of b. -/
theorem endRate_form (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (ω G x : ℝ) :
    endRate L b ω G x = (-G * (stretch L b)⁻¹ - ω) * (x/L) := by
  rw [endRate, stretchRate_form hL]
  have he : -G - ω - ω * (b/L) = -G - ω * stretch L b := by unfold stretch; ring
  rw [he, sub_mul, mul_assoc ω, mul_inv_cancel₀ (stretch_pos hL hb).ne', mul_one]

theorem endRate_lip (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hx : x ∈ Icc 0 L) (ω G F : ℝ) :
    |endRate L b ω G x - endRate L c ω F x| ≤
      2 * |G-F| + 4 * |F| * (|b-c|/L) := by
  have hp := zero_lt_one.trans_le hL
  rw [endRate_form hL hb, endRate_form hL hc, ← sub_mul, sub_sub_sub_cancel_right,
    abs_mul, abs_of_nonneg (div_nonneg hx.1 hp.le)]
  refine (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hx.2)).trans ?_
  rw [show -G * (stretch L b)⁻¹ - -F * (stretch L c)⁻¹ =
      (stretch L b)⁻¹ * (F-G) - F * ((stretch L b)⁻¹ - (stretch L c)⁻¹) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul F, abs_sub_comm F G]
  exact add_le_add (mul_le_mul_of_nonneg_right (stretch_inv_bound hL hb) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_left (stretch_inv_diff hL hb hc) (abs_nonneg F)).trans_eq (by ring))

section Derivatives

variable {l a : ℝ → ℝ} {ω d G t : ℝ}

theorem stretch_deriv (hl : HasDerivAt l ω t) (ha : HasDerivAt a d t)
    (hL : 1 ≤ l t) :
    HasDerivAt (fun r => stretch (l r) (a r)) ((d - ω * (a t / l t)) / l t) t := by
  have hp := (zero_lt_one.trans_le hL).ne'
  apply ((ha.div hl hp).const_add 1).congr_deriv
  field_simp

theorem stretchRate_eq (hl : HasDerivAt l ω t) (ha : HasDerivAt a d t)
    (hL : 1 ≤ l t) (x : ℝ) :
    deriv (fun r => stretch (l r) (a r)) t / stretch (l t) (a t) * x =
      stretchRate (l t) (a t) ω d x := by
  rw [(stretch_deriv hl ha hL).deriv, stretchRate_form hL]
  simp only [div_eq_mul_inv]
  ring

theorem endRate_eq (hl : HasDerivAt l ω t) (he : HasDerivAt (fun r => l r + a r) (-G) t)
    (hL : 1 ≤ l t) (x : ℝ) :
    deriv (fun r => stretch (l r) (a r)) t / stretch (l t) (a t) * x =
      endRate (l t) (a t) ω G x := by
  have ha : HasDerivAt a (-G-ω) t := by
    have eq : (fun r => l r + a r) - l = a := by funext r; simp
    rw [← eq]
    exact he.sub hl
  exact stretchRate_eq hl ha hL x

end Derivatives

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.stretch_pow_diff
#print axioms LengthGrowth.RotatingFront.Rows.Join.stretch_pow_lip
#print axioms LengthGrowth.RotatingFront.Rows.Join.stretchRate_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.endRate_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.endRate_lip
#print axioms LengthGrowth.RotatingFront.Rows.Join.endRate_eq

