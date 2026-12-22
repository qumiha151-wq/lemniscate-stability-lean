import Migration.Carrier.Release.LocalizedExpansion
import Migration.Carrier.Departure.PrescribedExit

/-! # Smooth quadratic localization of every rescaled ancient profile -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure
variable {t z k r c : ℝ}

def damp (p : ℝ × ℝ) := exp p.2 * expNegInvGlue (p.1/p.2)
def rem (p : ℝ × ℝ) := Segment.quotient damp p

theorem damp_smooth (z : ℝ) (p : 0 < k) : ContDiffAt ℝ ∞ damp (z,k) :=
  contDiffAt_snd.exp.mul ((expNegInvGlue.contDiff (n:=⊤)).contDiffAt.comp (z,k)
    (contDiffAt_fst.div contDiffAt_snd p.ne'))

theorem rem_smooth (z : ℝ) (p : 0 < k) : ContDiffAt ℝ ∞ rem (z,k) :=
  Segment.Good.smooth (fun _ _ => damp_smooth _ p)

theorem damp_eq (p : 0 < k) (m : 0 < z) :
    damp (z,k) = exp (k*(1-z⁻¹)) := by
  simp only [damp,expNegInvGlue,if_neg (div_pos m p).not_ge,← exp_add]
  congr 1
  rw [inv_div,div_eq_mul_inv]
  ring

@[simp] theorem damp_zero (k : ℝ) : damp (0,k) = 0 := by
  simp [damp,expNegInvGlue]

theorem damp_factor (z : ℝ) (p : 0 < k) :
    damp (z,k) = z*rem (z,k) := by
  have h : Segment.Good damp (z,k) := fun _ _ => damp_smooth _ p
  simpa only [rem,smul_eq_mul,damp_zero,sub_zero] using h.factor

theorem damp_range (p : 0 < k) (w : z ∈ Icc (0:ℝ) 1) :
    damp (z,k) ∈ Icc (0:ℝ) 1 := by
  rcases w.1.eq_or_lt with h|h
  · subst z; simp
  rw [damp_eq p h]
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos p.le
    (sub_nonpos.mpr (one_le_inv₀ h |>.mpr w.2)))⟩

theorem damp_window (p : 0 < k) (v : t ≤ 0) :
    damp (window t,k) = exp (k*t) := by
  rw [damp_eq p (window_pos v),window,inv_inv,sub_sub_cancel]

end

/-! ## The shape after removing the amplitude and time factors -/

section
open Departure
variable {t z k r c : ℝ}
variable (D : Branch) (x : ℝ)

def frequency (c : ℝ) := growth/2*c
theorem frequency_pos (p : 0 < c) : 0 < frequency c :=
  mul_pos (half_pos growth_pos) p

theorem interior (s : |r| ≤ 1/4) (v : z ∈ Icc (0:ℝ) 1) (p : 0 < c) :
    r * damp (z,frequency c) ∈ Strip.band := by
  obtain ⟨a,b⟩ := damp_range (frequency_pos p) v
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg a]
  exact (mul_le_of_le_one_right (abs_nonneg _) b).trans_lt (s.trans_lt (by norm_num))

def core (D : Branch) (q : ℝ × ℝ × ℝ × ℝ) :=
  let k := frequency q.2.2.1
  rem (q.2.1,k)^2 * D.shape (q.1*damp (q.2.1,k),q.2.2.2)

theorem core_smooth (s : |r| ≤ 1/4) (v : z ∈ Icc (0:ℝ) 1) (p : 0 < c) :
    ContDiffAt ℝ ∞ (core D) (r,z,c,x) := by
  let q := (r,z,c,x)
  have a : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => (w.2.1,frequency w.2.2.1)) q :=
    contDiffAt_fst.comp q contDiffAt_snd |>.prodMk
      (contDiffAt_const.mul contDiffAt_snd.snd.fst)
  have b := (damp_smooth z (frequency_pos p)).comp q a
  have d := (rem_smooth z (frequency_pos p)).comp q a
  have e := D.shape_regular.smooth _ (Strip.mem (interior s v p) x)
  exact (d.pow 2).mul (e.comp q ((contDiffAt_fst.mul b).prodMk contDiffAt_snd.snd.snd))

theorem core_per (s : |r| ≤ 1/4) (v : z ∈ Icc (0:ℝ) 1) (p : 0 < c) :
    core D (r,z,c,x+2*π) = core D (r,z,c,x) := by
  simp only [core,D.shape_regular.per _ (interior s v p) x]

end

/-! ## A pointwise and a neighborhood identity in physical time -/

section
open Departure
variable {t z k r c : ℝ}
variable (D : Branch) (x : ℝ)

theorem clock_link (p : 0 < c) (u : t < 1) (r : ℝ) :
    r*damp (window t,frequency c) = Branch.run r (c*t) := by
  have a : 0 < window t := inv_pos.mpr (sub_pos.mpr u)
  rw [damp_eq (frequency_pos p) a,window,inv_inv,sub_sub_cancel,Branch.run,frequency,mul_assoc]

theorem core_value (p : 0 < c) (u : t < 1) (h : Branch.run r (c*t) ∈ Strip.band) :
    D.displacement r (c*t) x = r^2 * window t^2 * core D (r,window t,c,x) := by
  rw [D.displacement_eq h,Strip.measured,← clock_link p u]
  simp only [core]
  nth_rw 1 [damp_factor (window t) (frequency_pos p)]
  ring

theorem core_past (s : |r| ≤ 1/4) (p : 0 < c) (v : t ≤ 0) :
    D.displacement r (c*t) x = r^2 * window t^2 * core D (r,window t,c,x) :=
  core_value D x p (v.trans_lt zero_lt_one) (Branch.run_band s
    (mul_nonpos_of_nonneg_of_nonpos p.le v))

theorem core_near (s : |r| ≤ 1/4) (p : 0 < c) (v : t ≤ 0) :
    ∀ᶠ τ in 𝓝 t, ∀ x,
      D.displacement r (c*τ) x = r^2 * window τ^2 * core D (r,window τ,c,x) := by
  have b : ContinuousAt (fun τ => Branch.run r (c*τ)) t :=
    (Branch.run_d r (c*t)).continuousAt.comp (x:=t) (f:=fun τ => c*τ)
      (continuousAt_const.mul continuousAt_id)
  have m := Branch.run_band s (mul_nonpos_of_nonneg_of_nonpos p.le v)
  filter_upwards [gt_mem_nhds (v.trans_lt zero_lt_one),
    b.eventually (isOpen_Ioo.mem_nhds m)] with τ k h x
  exact core_value D x p k h

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.damp_factor
#print axioms MigrationGeometry.Carrier.Release.damp_window
#print axioms MigrationGeometry.Carrier.Release.core_smooth
#print axioms MigrationGeometry.Carrier.Release.core_per
#print axioms MigrationGeometry.Carrier.Release.core_past
#print axioms MigrationGeometry.Carrier.Release.core_near
