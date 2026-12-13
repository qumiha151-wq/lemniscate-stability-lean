import LengthGrowth.ActualFlow.StripDeriv

/-! A deterministic extension of a unit arc by reflection. The extension
of order n uses the sign of the nth derivative under reflection at one.
Every order is antiperiodic under translation by two. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 600000

def arcMirror (n : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  let k := ⌊z/2⌋
  let x := z - 2*(k : ℝ)
  (-1:ℝ)^k * (if x ≤ 1 then f x else (-1:ℝ)^n * f (2-x))

def arcReflect (f : ℝ → ℝ) := arcMirror 0 f

theorem arcMirror_shift (n : ℕ) (f : ℝ → ℝ) (z : ℝ) (k : ℤ) :
    arcMirror n f (z + 2*(k:ℝ)) = (-1:ℝ)^k * arcMirror n f z := by
  have h : ⌊(z+2*(k:ℝ))/2⌋ = ⌊z/2⌋+k := by
    rw [show (z+2*(k:ℝ))/2 = z/2+k by ring,Int.floor_add_intCast]
  simp only [arcMirror,h,Int.cast_add,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  rw [show z + 2*(k:ℝ) - 2*((⌊z/2⌋:ℝ)+k) = z - 2*(⌊z/2⌋:ℝ) by ring]
  ring

theorem arcMirror_two (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    arcMirror n f (z+2) = -arcMirror n f z := by
  simpa using arcMirror_shift n f z 1

theorem arcMirror_periodic (n : ℕ) (f : ℝ → ℝ) : Function.Periodic (arcMirror n f) 4 := by
  intro z
  rw [show z+4 = z+2+2 by ring,arcMirror_two,arcMirror_two,neg_neg]

theorem arcMirror_cell (z : ℝ) :
    ∃ k : ℤ, z - 2*(k:ℝ) ∈ Ico (0:ℝ) 2 := by
  refine ⟨⌊z/2⌋,?_,?_⟩
  · linarith [Int.floor_le (z/2)]
  · linarith [Int.lt_floor_add_one (z/2)]

theorem arcMirror_eq (n : ℕ) (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    arcMirror n f z = f z := by
  obtain ⟨h₀,h₁⟩ := hz
  have hk : ⌊z/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  simp [arcMirror,hk,h₁]

theorem arcMirror_upper {n : ℕ} {f : ℝ → ℝ} (h₀ : Even n → f 0 = 0)
    (h₁ : Odd n → f 1 = 0) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) :
    arcMirror n f x = (-1:ℝ)^n * f (2-x) := by
  rcases hx with ⟨hlo,hhi⟩
  rcases hlo.eq_or_lt with rfl|hl
  · rw [arcMirror_eq _ _ (right_mem_Icc.mpr zero_le_one),show (2:ℝ)-1 = 1 by norm_num]
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_one_pow,one_mul]
    · rw [h₁ ho,mul_zero]
  rcases hhi.eq_or_lt with rfl|hu
  · rw [show (2:ℝ) = 0+2 by ring,arcMirror_two,arcMirror_eq _ _ (left_mem_Icc.mpr zero_le_one),
      show (0:ℝ)+2-(0+2) = 0 by ring]
    rcases Nat.even_or_odd n with he|ho
    · rw [h₀ he,mul_zero,neg_zero]
    · rw [ho.neg_one_pow,neg_one_mul]
  have hk : ⌊x/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  simp [arcMirror,hk,not_le.mpr hl]

theorem arcMirror_reflection {n : ℕ} {f : ℝ → ℝ} (h₀ : Even n → f 0 = 0)
    (h₁ : Odd n → f 1 = 0) (z : ℝ) :
    arcMirror n f (2-z) = (-1:ℝ)^n * arcMirror n f z := by
  obtain ⟨k,hk⟩ := arcMirror_cell z
  let x := z - 2*(k:ℝ)
  obtain ⟨hl,hu⟩ := hk
  have he : arcMirror n f (2-x) = (-1:ℝ)^n * arcMirror n f x := by
    rcases le_total x 1 with h|h
    · have hx : 2-x ∈ Icc (1:ℝ) 2 := ⟨by linarith,by unfold x; linarith⟩
      rw [arcMirror_upper h₀ h₁ hx,arcMirror_eq _ _ (show x ∈ Icc (0:ℝ) 1 from ⟨hl,h⟩)]
      rw [show (2:ℝ)-(2-x) = x by ring]
    · have hx : 2-x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; linarith,by linarith⟩
      rw [arcMirror_eq _ _ hx,arcMirror_upper h₀ h₁ (show x ∈ Icc (1:ℝ) 2 from ⟨h,hu.le⟩)]
      rcases neg_one_pow_eq_or (R := ℝ) n with hp|hp <;> rw [hp] <;> ring
  calc
    _ = arcMirror n f ((2-x)+2*((-k:ℤ):ℝ)) := by
      rw [show (2-x)+2*((-k:ℤ):ℝ) = 2-z by unfold x; push_cast; ring]
    _ = (-1:ℝ)^n * arcMirror n f (x+2*(k:ℝ)) := by
      rw [arcMirror_shift,arcMirror_shift,he,zpow_neg,← inv_zpow]
      simp only [inv_neg,inv_one]
      ring
    _ = _ := by rw [show x+2*(k:ℝ) = z by unfold x; ring]

theorem arcReflect_eq (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    arcReflect f z = f z := arcMirror_eq 0 f hz

theorem arcReflect_two (f : ℝ → ℝ) (z : ℝ) :
    arcReflect f (z+2) = -arcReflect f z := arcMirror_two 0 f z

theorem arcReflect_periodic (f : ℝ → ℝ) : Function.Periodic (arcReflect f) 4 :=
  arcMirror_periodic 0 f

theorem arcReflect_one {f : ℝ → ℝ} (h : f 0 = 0) (z : ℝ) :
    arcReflect f (2-z) = arcReflect f z := by
  simpa [arcReflect] using arcMirror_reflection (n := 0) (fun _ => h) (by simp) z

theorem arcReflect_neg {f : ℝ → ℝ} (h : f 0 = 0) (z : ℝ) :
    arcReflect f (-z) = -arcReflect f z := by
  rw [← neg_neg (arcReflect f (-z)),← arcReflect_two,show -z+2 = 2-z by ring,arcReflect_one h]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_eq
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_periodic
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_two
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_one
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_neg

