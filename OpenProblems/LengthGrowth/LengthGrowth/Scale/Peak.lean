import LengthGrowth.Scale.Virial

/-! Peak curvature controlled by energy and dissipation. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem square_inner (x y : V) {c : ℝ} (hc : 0 < c) :
    |⟪x,y⟫| ≤ c*‖x‖^2 + ‖y‖^2/(4*c) := by
  apply (abs_real_inner_le_norm ..).trans
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*c*‖x‖-‖y‖)]

theorem removal {W K F : V} {e m a c L : ℝ} (hl : 0 < L) (hc : 0 < c)
    (ha : L*a = 2*c*(1+L*c)) (he : e = ‖K‖^2/2) (hm : e ≤ m) :
    ‖W‖^2 + 2*a*e + L*|⟪W,F+a • K⟫| ≤
      L/(4*c)*‖F‖^2 + (3*(1+L*c)*m+(3+L*c)*a)*e +
      (1+L*c)*(‖W‖^2-3*e^2+⟪F,K⟫) := by
  have d := square_inner W (F + a • K) hc
  have z : ‖K‖^2 = 2*e := by linarith only [he]
  have ep : 0 ≤ e := by rw [he]; positivity
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,z] at d
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left d hl.le)) ?_
  have h : L*a/(2*c) = 1+L*c := (div_eq_iff (by positivity)).mpr (by linarith)
  have eq : L*(c*‖W‖^2+(‖F‖^2+2*(a*⟪F,K⟫)+a^2*(2*e))/(4*c)) =
      L*c*‖W‖^2+L/(4*c)*‖F‖^2+(1+L*c)*(⟪F,K⟫+a*e) := by
    rw [← h]
    ring
  rw [eq]
  linarith only [mul_nonneg (show 0 ≤ 1+L*c by positivity)
    (mul_nonneg (sub_nonneg.mpr hm) ep)]

namespace Arc
variable (p : Arc V)
def H (a x : ℝ) := ‖p.W x‖^2 + 2*a*p.e x
def Z (a x : ℝ) := ⟪p.W x,p.F x + a • p.K x⟫
def corr (x : ℝ) := ⟪p.W x,p.K x⟫
def corr' (x : ℝ) := ‖p.W x‖^2-3*p.e x^2+⟪p.F x,p.K x⟫
end Arc

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem dH (a x : ℝ) : HasDerivAt (p.H a) (2*p.Z a x) x := by
  apply ((h.Ws x).norm_sq.add ((h.es x).const_mul (2*a))).congr_deriv
  rw [h.es_W,Arc.Z,inner_add_right,real_inner_smul_right]
  ring

theorem dcorr (x : ℝ) : HasDerivAt p.corr (p.corr' x) x := by
  apply ((h.Ws x).inner ℝ (h.Ks x)).congr_deriv
  rw [Arc.Ks,inner_sub_right,real_inner_smul_right,h.pure,real_inner_self_eq_norm_sq]
  unfold Arc.corr'
  ring

theorem corrected {c a m x : ℝ} (hc : 0 < c) (ha : L*a = 2*c*(1+L*c))
    (hx : x ∈ Icc 0 L) (top : ∀ s ∈ Icc 0 L, p.e s ≤ m) :
    L*p.H a x ≤ L/(4*c)*p.diss L+(3*(1+L*c)*m+(3+L*c)*a)*p.energy L := by
  let R := fun s => (1+L*c)*p.corr s
  let r := fun s => (1+L*c)*p.corr' s
  let k := 3*(1+L*c)*m+(3+L*c)*a
  let g := fun s => L/(4*c)*p.d s + k*p.e s
  have w : p.W L = p.W 0 := by simpa using h.pW 0
  have v : p.K L = p.K 0 := by simpa using h.pK 0
  have pH : p.H a L = p.H a 0 := by unfold Arc.H Arc.e; rw [w,v]
  have pR : R L = R 0 := by unfold R Arc.corr; rw [w,v]
  have cr : Continuous r := (((h.cW.norm.pow 2).sub
    ((h.ce.pow 2).const_mul _)).add (h.cF.inner h.cK)).const_mul _
  have cg : Continuous g := (h.cd.const_mul _).add (h.ce.const_mul _)
  have cf : Continuous (p.Z a) := h.cW.inner (h.cF.add (continuous_const.smul h.cK))
  have d (s : ℝ) : HasDerivAt R (r s) s := (h.dcorr s).const_mul _
  have u := subtract_derivative hx pH pR cf cr cg (h.dH a) d
    (fun s hs => removal (W:=p.W s) (K:=p.K s) (F:=p.F s) h.pos hc ha rfl (top s hs))
  apply u.trans_eq
  unfold g
  rw [intervalIntegral.integral_add (f:=fun s => L/(4*c)*p.d s)
    (g:=fun s => k*p.e s) ((h.cd.const_mul _).intervalIntegrable ..)
    ((h.ce.const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl
end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem peak_arithmetic {m E D L : ℝ} (lm : 0 ≤ m) (le : 0 < E)
    (ld : 0 ≤ D) (hl : 0 < L) (vir : E^2 ≤ L^3*D)
    (corr : ∀ c a : ℝ, 0 < c → 0 < a → L*a = 2*c*(1+L*c) →
      L*(m^2+2*a*m) ≤ L/(4*c)*D+(3*(1+L*c)*m+(3+L*c)*a)*E) :
    m^3 ≤ 64*E*D := by
  rcases le_or_gt (L*m) (4*E) with v|v
  · apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
    linarith only [pow_le_pow_left₀ (mul_nonneg hl.le lm) v 3,
      mul_le_mul_of_nonneg_left vir le.le]
  have mp : 0 < m := pos_of_mul_pos_right (by linarith : 0 < L*m) hl.le
  let c := m / (24 * E)
  have cp : 0 < c := by unfold c; positivity
  let a := 2*c*(1+L*c)/L
  have ap : 0 < a := by unfold a; positivity
  have q := corr c a cp ap (by unfold a; field_simp)
  have ce : c*E=m/24 := by unfold c; field_simp
  have b : 3*(1+L*c)*E ≤ 7/8*L*m :=
    by linarith only [v,congrArg (fun w => L*w) ce]
  have k : (3+L*c)*E ≤ 2*L*m :=
    by linarith only [v,le,congrArg (fun w => L*w) ce]
  have t : L*(m^2/8) ≤ L/(4*c)*D := by
    linarith only [q,mul_le_mul_of_nonneg_right b mp.le,mul_le_mul_of_nonneg_right k ap.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at t
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right t le.le,
    congrArg (fun w => L*m^2*w) ce,mul_nonneg (mul_nonneg hl.le le.le) ld]

namespace Curve
variable [CompleteSpace V] {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem control {m x : ℝ} (hx : x ∈ Icc 0 L) (eq : p.e x = m)
    (top : ∀ s ∈ Icc 0 L, p.e s ≤ m) :
    m^3 ≤ 64*p.energy L*p.diss L := by
  have n := eq ▸ p.en x
  have d : 0 ≤ p.diss L :=
    intervalIntegral.integral_nonneg_of_forall h.pos.le p.dn
  apply peak_arithmetic n h.energy_pos d h.pos h.virial
  intro c a hc _ ha
  refine le_trans ?_ (h.corrected hc ha hx top)
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  unfold Arc.H
  rw [← eq]
  exact add_le_add (pow_le_pow_left₀ (p.en x) (h.W_floor x) 2) le_rfl

theorem peak : ∃ M : ℝ, 0 < M ∧ M^6 ≤ 512*p.energy L*p.diss L ∧
    ∀ s : ℝ, p.e s ≤ M^2/2 := by
  obtain ⟨x,hx,w⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.pos.le)
    h.ce.continuousOn
  have u := h.control hx rfl (fun _ v => w v)
  have b : 0 < ‖p.K x‖ := by
    by_contra! j
    have z := le_antisymm j (norm_nonneg _)
    have y : p.energy L ≤ ∫ _s in (0:ℝ)..L, 0 :=
      intervalIntegral.integral_mono_on h.pos.le (h.ce.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..)
        (fun _ v => (w v).trans (by simp [Arc.e,z]))
    simp only [intervalIntegral.integral_zero] at y
    exact h.energy_pos.not_ge y
  refine ⟨‖p.K x‖,b,?_,?_⟩
  · unfold Arc.e at u
    linarith only [u]
  · intro s
    obtain ⟨n,v,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos s 0
    rw [zero_add] at v
    exact (h.pe.sub_zsmul_eq n (x:=s)).symm.le.trans (w (Ico_subset_Icc_self v))
end Curve

end

end LengthGrowth.Scale
