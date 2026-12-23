import Migration.Carrier.Pulse.CubicMean

/-! # The exact density current under reflection at both boundaries -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow Fold

structure Family where
  A : Envelope
  S : Patch
  d : Field
  ε : ℝ
  good : S.Interior A.D A.K d ε

theorem build (A : Envelope) : ∃ F : Family, F.A = A := by
  have h (q : ℝ) (hq : q∈A.K) : sin q≠0 :=
    (sin_pos_of_pos_of_lt_pi (A.inside hq).1
      ((A.inside hq).2.trans (by linarith [Real.pi_pos]))).ne'
  obtain ⟨S,d,ε,g⟩ := Patch.interior_pulse A.smooth A.compact h
  exact ⟨⟨A,S,d,ε,g⟩,rfl⟩

namespace Family
variable (F : Family) {q l N t : ℝ}

def chart (q : ℝ) : Prop := angle q ∈ Ioo 0 (π/2) ∧ F.S.Side (angle q)

theorem chart_of_mem (i : angle q ∈ F.A.K) : F.chart q :=
  ⟨F.A.inside i,F.good.side _ i⟩

theorem near (a : F.chart q) : ∀ᶠ y in 𝓝 q, F.chart y :=
  (angle_cont.continuousAt.eventually (isOpen_Ioo.eventually_mem a.1)).and
    (angle_cont.continuousAt.eventually a.2.near)

def y (l N t q : ℝ) := F.S.physicalY l N t (angle q)
def V (l N t q : ℝ) := F.S.physicalV l N t (angle q)
def z (l N t q : ℝ) := deriv (F.y l N t) q
def B (l N t q : ℝ) := Auxiliary.factorB (F.z l N t q / sin q) (F.V l N t q)
def D (l N t q : ℝ) := Real.sqrt (1+2*F.B l N t q)
def I (l N t q : ℝ) := (1+F.V l N t q) * deriv (fun x => sin x^2 * F.B l N t x) q

def gain (l q : ℝ) := F.S.gain l (angle q)
def trace (l q : ℝ) := F.S.firstTrace l (angle q)

theorem absent (i : angle q ∉ F.A.K) (l N t : ℝ) :
    F.y l N t q=0 ∧ F.V l N t q=0 ∧ F.gain l q=0 ∧ F.trace l q=0 := by
  apply F.S.vanish l N (angle q) _ _ t
  · rw [F.good.shape]; exact F.A.off _ i
  · rw [F.good.shape]; exact F.A.away_derivative i

theorem absent_z (i : angle q ∉ F.A.K) (l N t : ℝ) : F.z l N t q = 0 := by
  apply HasDerivAt.deriv
  exact (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
    ((F.A.absent i).mono fun y hy => (F.absent hy l N t).1)

theorem absent_B (i : angle q ∉ F.A.K) (l N t : ℝ) : F.B l N t q = 0 := by
  simp [B,F.absent_z i,(F.absent i l N t).2.1,Auxiliary.factorB]

theorem absent_B_deriv (i : angle q ∉ F.A.K) (l N t : ℝ) :
    HasDerivAt (fun x => sin x^2 * F.B l N t x) 0 q := by
  apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [F.A.absent i] with x hx
  rw [F.absent_B hx,mul_zero]

theorem absent_I (i : angle q ∉ F.A.K) (l N t : ℝ) : F.I l N t q=0 := by
  rw [I,(F.absent_B_deriv i l N t).deriv,mul_zero]

end Family

end

/-! ## Orientation signs, squared slope and the physical density current under reflection -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

theorem z_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.z l N t q = orient q * F.S.physicalZ l N t (angle q) := by
  rw [mul_comm]
  exact ((F.S.height_q (a.trans F.good.le) n b.2 k).comp q (Fold.derivative b.1)).deriv

theorem z_q (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    HasDerivAt (F.z l N t) (deriv (F.S.physicalZ l N t) (angle q)) q := by
  have w := (F.S.slope_q (a.trans F.good.le) n b.2 k).differentiableAt.hasDerivAt
  have u := (w.comp q (Fold.derivative b.1)).const_mul (orient q)
  apply HasDerivAt.congr_of_eventuallyEq (u.congr_deriv _) _
  swap
  · filter_upwards [F.near b,orient_locally b.1] with y e i
    rw [F.z_eq a n k e,i,Function.comp_apply]
  · rw [mul_left_comm,←pow_two,orient_sq,mul_one]

theorem slope_square (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    (F.z l N t q / sin q)^2 = sample F.S.slope l N (N^2*t) (angle q)^2 := by
  have i := (regular b.1).1
  rw [F.z_eq a n k b,div_pow,mul_pow,orient_sq,one_mul,Patch.physicalZ,
    mul_pow,sin_angle,sq_abs]
  field_simp

theorem B_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.B l N t q = Patch.physicalB F.d l N t (angle q) := by
  have w := F.good.toRatio.strain_exact a (Patch.inverse n) (interior_subset b.2.1)
    (N^2*t) (N*angle q)
  rw [B,Auxiliary.factorB,F.slope_square a n k b,Patch.physicalB,sample,sample,w]
  rfl

theorem D_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.D l N t q = Patch.physicalD F.d l N t (angle q) := by
  rw [D,F.B_eq a n k b,F.good.toPositive.physical_root a n b.2 k]

theorem V_pos (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (q : ℝ) : 0<1+F.V l N t q := by
  by_cases b : angle q ∈ F.A.K
  · exact F.good.toPositive.mass_pos a (Patch.inverse n) (interior_subset (F.good.side _ b).1)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k) (N*angle q)
  rw [(F.absent b l N t).2.1,add_zero]
  exact zero_lt_one

theorem B_q (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    HasDerivAt (fun x => sin x^2 * F.B l N t x)
      (F.S.physicalI F.d l N t (angle q) / (1+F.V l N t q) * orient q) q := by
  have u := F.good.toPositive.strain_q a n b.2 k
  apply (u.comp q (Fold.derivative b.1)).congr_of_eventuallyEq
  filter_upwards [F.near b] with y i
  rw [Function.comp_apply,F.B_eq a n k i,Fold.sin_angle,sq_abs]

theorem I_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.I l N t q = orient q * F.S.physicalI F.d l N t (angle q) := by
  rw [I,(F.B_q a n k b).deriv,←mul_assoc,mul_div_cancel₀ _ (F.V_pos a n k q).ne',mul_comm]

theorem I_q (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    HasDerivAt (F.I l N t) (F.S.rate F.d l N (angle q) t) q := by
  have w := (F.good.toPositive.flux_q a n b.2 t).differentiableAt.hasDerivAt
  have u := (w.comp q (Fold.derivative b.1)).const_mul (orient q)
  apply HasDerivAt.congr_of_eventuallyEq (u.congr_deriv _) _
  swap
  · filter_upwards [F.near b,orient_locally b.1] with y e i
    rw [F.I_eq a n k e,i,Function.comp_apply]
  · rw [mul_left_comm,←pow_two,orient_sq,mul_one]
    rfl

end Family

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.build
#print axioms MigrationGeometry.Carrier.Pulse.Family.absent
#print axioms MigrationGeometry.Carrier.Pulse.Family.absent_I
#print axioms MigrationGeometry.Carrier.Pulse.Family.z_q
#print axioms MigrationGeometry.Carrier.Pulse.Family.B_eq
#print axioms MigrationGeometry.Carrier.Pulse.Family.I_q
