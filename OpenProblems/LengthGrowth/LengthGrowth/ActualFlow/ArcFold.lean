import LengthGrowth.ActualFlow.ArcMirror

/-! Two-periodic reflection of a unit arc. The two ends carry the same
parity. Odd rows vanish at both ends and even rows need no value condition. -/

noncomputable section
open Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

def arcFold (n : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  let k := ⌊z/2⌋
  let x := z - 2*(k : ℝ)
  if x ≤ 1 then f x else (-1:ℝ)^n * f (2-x)

theorem arcFold_shift (n : ℕ) (f : ℝ → ℝ) (z : ℝ) (k : ℤ) :
    arcFold n f (z + 2*(k:ℝ)) = arcFold n f z := by
  have h : ⌊(z+2*(k:ℝ))/2⌋ = ⌊z/2⌋+k := by
    rw [show (z+2*(k:ℝ))/2 = z/2+k by ring,Int.floor_add_intCast]
  simp only [arcFold,h,Int.cast_add]
  rw [show z + 2*(k:ℝ) - 2*((⌊z/2⌋:ℝ)+k) = z - 2*(⌊z/2⌋:ℝ) by ring]

theorem arcFold_two (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    arcFold n f (z+2) = arcFold n f z := by
  simpa using arcFold_shift n f z 1

theorem arcFold_periodic (n : ℕ) (f : ℝ → ℝ) : Function.Periodic (arcFold n f) 4 := by
  intro z
  rw [show z+4 = z+2+2 by ring,arcFold_two,arcFold_two]

theorem arcFold_eq (n : ℕ) (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    arcFold n f z = f z := by
  obtain ⟨h₀,h₁⟩ := hz
  have hk : ⌊z/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  simp [arcFold,hk,h₁]

theorem arcFold_upper {n : ℕ} {f : ℝ → ℝ} (h₀ : Odd n → f 0 = 0)
    (h₁ : Odd n → f 1 = 0) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) :
    arcFold n f x = (-1:ℝ)^n * f (2-x) := by
  rcases hx with ⟨hlo,hhi⟩
  rcases hlo.eq_or_lt with rfl|hl
  · rw [arcFold_eq _ _ (right_mem_Icc.mpr zero_le_one),show (2:ℝ)-1 = 1 by norm_num]
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_one_pow,one_mul]
    · rw [h₁ ho,mul_zero]
  rcases hhi.eq_or_lt with rfl|hu
  · rw [show (2:ℝ) = 0+2 by ring,arcFold_two,arcFold_eq _ _ (left_mem_Icc.mpr zero_le_one),
      show (0:ℝ)+2-(0+2) = 0 by ring]
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_one_pow,one_mul]
    · rw [h₀ ho,mul_zero]
  have hk : ⌊x/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  simp [arcFold,hk,not_le.mpr hl]

private theorem arcFold_glue {u v : ℝ → ℝ}
    (hu : ∀ z : ℝ, u (z+2) = u z) (hv : ∀ z : ℝ, v (z+2) = v z)
    (hl : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (v z) (Icc 0 1) z)
    (hr : ∀ z ∈ Icc (1:ℝ) 2, HasDerivWithinAt u (v z) (Icc 1 2) z)
    (z : ℝ) (hz : z ∈ Ico (0:ℝ) 2) : HasDerivAt u (v z) z := by
  rcases hz.1.eq_or_lt with h|h
  · subst z
    have hx : (0:ℝ)+2 ∈ Icc (1:ℝ) 2 := by norm_num
    have hm : MapsTo (fun y : ℝ => y+2) (Icc (-1) 0) (Icc 1 2) := by
      rintro y ⟨ha,hb⟩
      constructor <;> dsimp <;> linarith
    have hd := (hr _ hx).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const 2).hasDerivWithinAt hm
    rw [hv,mul_one] at hd
    have he : HasDerivWithinAt u (v 0) (Icc (-1) 0) 0 := by
      refine hd.congr (fun x _ => ?_) ?_ <;> simp only [Function.comp_apply,hu]
    have h₀ := he.union (hl 0 (left_mem_Icc.mpr zero_le_one))
    rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at h₀
    exact h₀.hasDerivAt (Icc_mem_nhds (by norm_num) zero_lt_one)
  rcases lt_trichotomy z 1 with hx|hx|hx
  · exact (hl z ⟨h.le,hx.le⟩).hasDerivAt (Icc_mem_nhds h hx)
  · subst z
    have h₁ := (hl 1 (right_mem_Icc.mpr zero_le_one)).union (hr 1 (by norm_num))
    rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num)] at h₁
    exact h₁.hasDerivAt (Icc_mem_nhds zero_lt_one (by norm_num))
  · exact (hr z ⟨hx.le,hz.2.le⟩).hasDerivAt (Icc_mem_nhds hx hz.2)

/-- One differentiation flips the sign of the reflected half of each cell. -/
theorem arcFold_deriv {f g : ℝ → ℝ} {n : ℕ}
    (hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g z) (Icc 0 1) z)
    (h₀ : Odd n → f 0 = 0) (h₁ : Odd n → f 1 = 0)
    (k₀ : Odd (n+1) → g 0 = 0) (k₁ : Odd (n+1) → g 1 = 0)
    (z : ℝ) : HasDerivAt (arcFold n f) (arcFold (n+1) g z) z := by
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (arcFold n f) (arcFold (n+1) g x) (Icc 0 1) x := by
    rw [arcFold_eq _ _ hx]
    exact (hd _ hx).congr_of_mem (fun _ hy => arcFold_eq _ _ hy) hx
  have hr (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      HasDerivWithinAt (arcFold n f) (arcFold (n+1) g x) (Icc 1 2) x := by
    have hm : MapsTo (fun y : ℝ => 2-y) (Icc 1 2) (Icc 0 1) := by
      rintro y ⟨ha,hb⟩
      constructor <;> dsimp <;> linarith
    have h := ((hd _ (hm hx)).comp x ((hasDerivAt_id' x).const_sub 2).hasDerivWithinAt
      hm).const_mul ((-1:ℝ)^n)
    apply HasDerivWithinAt.congr_deriv
      (h.congr_of_mem (fun _ hy => arcFold_upper h₀ h₁ hy) hx)
    rw [arcFold_upper k₀ k₁ hx,pow_succ]
    ring
  obtain ⟨k,hk⟩ := arcMirror_cell z
  have he (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
      arcFold m w x = arcFold m w (x-2*(k:ℝ)) := by
    rw [← arcFold_shift m w (x-2*(k:ℝ)) k,sub_add_cancel]
  have h := arcFold_glue (arcFold_two n f) (arcFold_two (n+1) g) hl hr _ hk
  have hd' := h.comp z ((hasDerivAt_id' z).sub_const (2*(k:ℝ)))
  rw [mul_one,← he] at hd'
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall (he n f))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arcFold_eq
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcFold_two
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcFold_periodic
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcFold_deriv

