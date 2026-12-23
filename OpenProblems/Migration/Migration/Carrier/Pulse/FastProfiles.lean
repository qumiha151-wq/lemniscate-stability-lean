import Migration.Carrier.Pulse.SwitchMean

/-! # All physical fields of the fast background on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold WaveFlow.Slow.Time
open WaveFlow.Slow.Patch

abbrev Profile := ℝ → ℝ → ℝ → ℝ → ℝ

/-- The four variables of a profile are amplitude, frequency, physical time, angle. -/
def Fast (ε : ℝ) (w : ℝ → ℝ) (f : Profile) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N → ∀ q : ℝ,
    ContDiffOn ℝ ∞ (fun r => f l N (r/N^2) q) (Iic 0) ∧
    ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin j (fun x => f l N (x/N^2) q) (Iic 0) r| ≤
        C * |l| * w N * Real.exp (r/2)

namespace Family
variable (F : Family)

theorem fast_sample {g : Slow.Field} {f : Profile} {w : ℝ → ℝ}
    (c : ℝ → ℝ → ℝ)
    (d : ∀ j, Regular F.good.toPositive.domain j (value g))
    (b : ∀ N : ℝ, 1≤N → ∀ q : ℝ, |c N q| ≤ w N)
    (e : ∀ l : ℝ, |l|≤F.ε → ∀ N : ℝ, 1≤N → ∀ t : ℝ, t≤0 → ∀ q, F.chart q →
      f l N t q = c N q * sample g l N (N^2*t) (angle q))
    (z : ∀ l N t q, angle q ∉ F.A.K → f l N t q = 0) :
    Fast F.ε w f := by
  intro j
  obtain ⟨C,k,u⟩ := (d j).time_bound
  refine ⟨C,k,fun l hl N n q => ?_⟩
  have a := hl.trans_lt (half_lt_self F.good.pos)
  have m : 1<N := by linarith
  have h := b N m.le q
  by_cases i : angle q ∈ F.A.K
  · have s := F.good.toPositive.inside_sample a m (F.good.side _ i)
    have y : EqOn (fun x => f l N (x/N^2) q)
        (fun x => c N q * value g (samplePoint l N (angle q)) x) (Iic 0) := by
      intro r hr
      dsimp only
      rw [e l a.le N m.le _ (div_nonpos_of_nonpos_of_nonneg hr (sq_nonneg N)) _
        (F.chart_of_mem i),mul_div_cancel₀ _ (pow_ne_zero 2 (zero_lt_one.trans m).ne' : N^2≠0)]
      rfl
    have v : ContDiffOn ℝ ∞ (value g (samplePoint l N (angle q))) (Iic 0) :=
      contDiffOn_infty.mpr fun j => (d j).time_smooth s
    refine ⟨(contDiffOn_const.mul v).congr y,fun r hr => ?_⟩
    have t : r∈Iic 0 := hr
    rw [iteratedDerivWithin_congr y t,iteratedDerivWithin_const_mul t (uniqueDiffOn_Iic 0) _
      (((d j).time_smooth s).contDiffWithinAt t),abs_mul]
    apply (mul_le_mul h (u _ s r hr) (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq
    simp only [samplePoint,decayFactor]
    ring
  · have y : (fun x => f l N (x/N^2) q) = fun _ => (0:ℝ) := funext fun _ => z _ _ _ _ i
    rw [y]
    refine ⟨contDiffOn_const,fun r _ => ?_⟩
    have w₀ := (abs_nonneg _).trans h
    have v : iteratedDerivWithin j (fun _ : ℝ => (0:ℝ)) (Iic 0) = 0 := by
      clear u
      induction j with
      | zero => rw [iteratedDerivWithin_zero]; rfl
      | succ j ih => rw [iteratedDerivWithin_succ,ih]; ext; simp
    rw [v,Pi.zero_apply,abs_zero]
    positivity

end Family

end

/-! ## Height, slope, density, strain and metric estimates on the whole circle -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold WaveFlow.Slow.Time
open WaveFlow.Slow.Patch
namespace Family
variable (F : Family)

theorem fast_y : Fast F.ε (fun N => N⁻¹) F.y := by
  refine F.fast_sample (g:=F.S.Y) (fun N q => N⁻¹*sin (angle q))
    (fun j => (F.good.toPositive.bootstrap j).1) ?_ ?_ (fun _ _ _ _ h => (F.absent h _ _ _).1)
  · intro N n q
    have v := inv_pos.mpr (zero_lt_one.trans_le n)
    rw [abs_mul,abs_of_pos v]
    exact mul_le_of_le_one_right v.le (abs_sin_le_one _)
  · intros
    rw [y,physicalY,mul_assoc]

theorem fast_z : Fast F.ε (fun _ => 1) F.z := by
  let p := F.good.toPositive
  refine F.fast_sample (g:=F.S.slope) (fun _ q => orient q*sin (angle q))
    (fun j => p.slope_regular (p.bootstrap j).1) ?_ ?_ (fun _ _ _ _ h => F.absent_z h _ _ _)
  · intro N n q
    have h : |orient q| = 1 := by
      rcases sq_eq_one_iff.mp (orient_sq q) with w|w <;> simp [w]
    rw [abs_mul,h,one_mul]
    exact abs_sin_le_one _
  · intro l a N n t k q h
    rw [F.z_eq a n k h,physicalZ,mul_assoc]

theorem fast_V : Fast F.ε (fun _ => 1) F.V := by
  refine F.fast_sample (g:=F.S.V) (fun _ _ => 1)
    (fun j => (F.good.toPositive.bootstrap j).2) (by simp) ?_
    (fun _ _ _ _ h => (F.absent h _ _ _).2.1)
  intros
  rw [one_mul]
  rfl

theorem fast_B : Fast F.ε (fun _ => 1) F.B := by
  let p := F.good.toPositive
  refine F.fast_sample (g:=strain F.d) (fun _ _ => 1)
    (fun j => p.strain_regular (p.bootstrap j).1 (p.bootstrap j).2)
    (by simp) ?_ (fun _ _ _ _ h => F.absent_B h _ _ _)
  intro l a N n t k q h
  rw [F.B_eq a n k h,one_mul]
  rfl

theorem fast_D : Fast F.ε (fun _ => 1) (fun l N t q => F.D l N t q - 1) := by
  let p := F.good.toPositive
  refine F.fast_sample (g:=F.d) (fun _ _ => 1)
    (fun j => p.ratio_regular (p.bootstrap j).1 (p.bootstrap j).2) (by simp) ?_ ?_
  · intro l a N n t k q h
    rw [F.D_eq a n k h,physicalD,add_sub_cancel_left,one_mul]
  · intro l N t q i
    simp [D,F.absent_B i]

end Family

end

/-! ## One-derivative fields and the two physical errors -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold WaveFlow.Slow.Time
open WaveFlow.Slow.Patch
namespace Family
variable (F : Family)

def zq (l N t q : ℝ) := deriv (F.z l N t) q

theorem fast_zq : Fast F.ε id F.zq := by
  let p := F.good.toPositive
  refine F.fast_sample (g:=F.S.bend) (fun N q => N*sin (angle q))
    (fun j => p.bend_regular (p.bootstrap j).1) ?_ ?_ ?_
  · intro N n q
    have w := zero_lt_one.trans_le n
    rw [abs_mul,abs_of_pos w]
    exact mul_le_of_le_one_right w.le (abs_sin_le_one _)
  · intro l a N n t k q h
    rw [zq,(F.z_q a n k h).deriv,(F.S.slope_q (a.trans F.good.le) n h.2 k).deriv]
  · intro l N t q i
    exact ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ hy => F.absent_z hy l N t)).deriv

theorem fast_I : Fast F.ε id F.I := by
  let p := F.good.toPositive
  refine F.fast_sample (g:=F.S.current F.d) (fun N q => orient q * (N*sin (angle q)^2))
    (fun j => p.current_regular (p.bootstrap j).1 (p.bootstrap j).2)
    ?_ ?_ (fun _ _ _ _ h => F.absent_I h _ _ _)
  · intro N n q
    have w := zero_lt_one.trans_le n
    have h : |orient q| = 1 := by
      rcases sq_eq_one_iff.mp (orient_sq q) with w|w <;> simp [w]
    rw [abs_mul,h,one_mul,abs_mul,abs_of_pos w,abs_pow]
    exact mul_le_of_le_one_right w.le (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
  · intro l a N n t k q h
    rw [F.I_eq a n k h,physicalI,mul_assoc,mul_assoc]

theorem fast_E : Fast F.ε (fun N => N⁻¹) F.heightError := by
  intro j
  obtain ⟨C,c,u⟩ := F.all_angles j
  exact ⟨C,c,fun l hl N n q =>
    ⟨(u l hl N n q).1,fun r k => ((u l hl N n q).2.2 r k).1⟩⟩

theorem fast_P : Fast F.ε (fun N => N⁻¹^2) F.massError := by
  intro j
  obtain ⟨C,c,u⟩ := F.all_angles j
  exact ⟨C,c,fun l hl N n q =>
    ⟨(u l hl N n q).2.1,fun r k => ((u l hl N n q).2.2 r k).2⟩⟩

end Family

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_sample
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_y
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_z
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_B
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_D
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_V
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_I
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_zq
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_E
#print axioms MigrationGeometry.Carrier.Pulse.Family.fast_P
