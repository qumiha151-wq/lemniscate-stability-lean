import LengthGrowth.Scale.Alternating

/-! The cutoff, the corrected density and the algebra of the local balance. -/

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

def width := quiet^2/16
def tiny := width / (2*4096^2)

theorem width_pos : 0 < width := by norm_num [width,quiet]
theorem tiny_pos : 0 < tiny := by norm_num [tiny,width,quiet]
theorem tiny_le : tiny ≤ quiet := by norm_num [tiny,width,quiet]

def χ (u : ℝ) := smoothTransition ((2*width-u)/width)
def slopeχ (u : ℝ) := 2*deriv χ u
def bendχ := deriv slopeχ

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  smoothTransition.contDiff.comp (((contDiff_const (c:=(2*width))).sub contDiff_id).div_const _)

theorem slopeχ_smooth : ContDiff ℝ ∞ slopeχ :=
  contDiff_const.mul (contDiff_infty_iff_deriv.mp χ_smooth).2

@[fun_prop] theorem cχ : Continuous χ := χ_smooth.continuous
@[fun_prop] theorem csχ : Continuous slopeχ := slopeχ_smooth.continuous
@[fun_prop] theorem cbχ : Continuous bendχ :=
  (contDiff_infty_iff_deriv.mp slopeχ_smooth).2.continuous

theorem dχ (u : ℝ) : HasDerivAt χ (slopeχ u/2) u := by
  apply ((contDiff_infty_iff_deriv.mp χ_smooth).1 u).hasDerivAt.congr_deriv
  unfold slopeχ
  ring

theorem dsχ (u : ℝ) : HasDerivAt slopeχ (bendχ u) u :=
  ((contDiff_infty_iff_deriv.mp slopeχ_smooth).1 u).hasDerivAt

theorem χ01 (u : ℝ) : χ u ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem χ_lo {u : ℝ} (h : u < width) : χ u = 1 := by
  apply smoothTransition.one_of_one_le
  exact (one_le_div width_pos).mpr (by linarith)

theorem χ_hi {u : ℝ} (h : 2*width < u) : χ u = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h.le) width_pos.le)

theorem sχ_lo {u : ℝ} (h : u < width) : slopeχ u = 0 := by
  have j : χ =ᶠ[𝓝 u] fun _ => 1 :=
    (gt_mem_nhds h).mono fun _ g => χ_lo g
  rw [slopeχ,j.deriv_eq,deriv_const,mul_zero]

theorem sχ_hi {u : ℝ} (h : 2*width < u) : slopeχ u = 0 := by
  have j : χ =ᶠ[𝓝 u] fun _ => 0 :=
    (lt_mem_nhds h).mono fun _ g => χ_hi g
  rw [slopeχ,j.deriv_eq,deriv_const,mul_zero]

theorem bχ_lo {u : ℝ} (h : u < width) : bendχ u = 0 := by
  have j : slopeχ =ᶠ[𝓝 u] fun _ => 0 :=
    (gt_mem_nhds h).mono fun _ g => sχ_lo g
  rw [bendχ,j.deriv_eq,deriv_const]

theorem bχ_hi {u : ℝ} (h : 2*width < u) : bendχ u = 0 := by
  have j : slopeχ =ᶠ[𝓝 u] fun _ => 0 :=
    (lt_mem_nhds h).mono fun _ g => sχ_hi g
  rw [bendχ,j.deriv_eq,deriv_const]

structure CutBound (N : ℝ) : Prop where
  one : 1 ≤ N
  s : ∀ x : ℝ, |slopeχ x| ≤ N
  b : ∀ x : ℝ, |bendχ x| ≤ N

theorem CutBound.pos {N : ℝ} (h : CutBound N) : 0 < N := lt_of_lt_of_le zero_lt_one h.one

theorem cut_bound : ∃ N, CutBound N := by
  obtain ⟨s,hs⟩ := (isCompact_Icc (a:=width) (b:=2*width)).exists_bound_of_continuousOn
    csχ.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=width) (b:=2*width)).exists_bound_of_continuousOn
    cbχ.continuousOn
  let N := max 1 (max s b)
  have l : 1 ≤ N := le_max_left ..
  have n : 0 ≤ N := zero_le_one.trans l
  refine ⟨N,l,?_,?_⟩
  · intro x
    rcases lt_or_ge x width with i|i
    · rwa [sχ_lo i,abs_zero]
    rcases lt_or_ge (2*width) x with j|j
    · rwa [sχ_hi j,abs_zero]
    rw [← Real.norm_eq_abs]
    exact (hs _ ⟨i,j⟩).trans ((le_max_left ..).trans (le_max_right ..))
  · intro x
    rcases lt_or_ge x width with i|i
    · rwa [bχ_lo i,abs_zero]
    rcases lt_or_ge (2*width) x with j|j
    · rwa [bχ_hi j,abs_zero]
    rw [← Real.norm_eq_abs]
    exact (hb _ ⟨i,j⟩).trans ((le_max_right ..).trans (le_max_right ..))

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data
variable (q s t k : Data V)

/-- The mixed variation of the recovered vector on the active set. -/
def d2 (s t k : Data V) : V :=
  q.n⁻¹ • (k.A • q.B + s.A • t.B + t.A • s.B + q.A • k.B +
    k.C q.B + s.C t.B + t.C s.B + q.C k.B -
    (2*(⟪s.B,t.B⟫ + ⟪q.B,k.B⟫)) • q.Z -
    (2*⟪q.B,s.B⟫) • q.dz t - (2*⟪q.B,t.B⟫) • q.dz s)

theorem mixed (s t k : Data V) : q.d2 s t k = q.d2 t s k := by
  unfold d2
  rw [real_inner_comm s.B t.B]
  module

/-- Both maxima are inactive wherever the cutoff can move. -/
def σ := max (‖q.Z‖^2) (q.A^2)
def b := slopeχ q.σ
def g := q.b * q.σ
def c := χ q.σ + q.g
def H := q.g • q.Z

def db := 2*bendχ q.σ*⟪q.Z,q.dz s⟫
def dg := q.db s*q.σ + q.b*(2*⟪q.Z,q.dz s⟫)
def dc := q.b*⟪q.Z,q.dz s⟫ + q.dg s
def dH := q.dg s • q.Z + q.g • q.dz s

def pair := ⟪q.U q.Z,q.dz s⟫
def dpair := ⟪t.U q.Z+q.U (q.dz t),q.dz s⟫ + ⟪q.U q.Z,q.d2 s t k⟫
def correction := q.b*q.pair s
def dcorr := q.db t*q.pair s + q.b*q.dpair s t k

/-- The localized density is paired with the corresponding flux. -/
def I := q.c*q.A - ⟪q.H,q.B⟫ + q.correction s
def Φ (P : ℝ) (Q : V) := q.c*P - ⟪q.H,Q⟫ + q.correction t

def di := q.dc t*q.A + q.c*t.A - (⟪q.dH t,q.B⟫+⟪q.H,t.B⟫) + q.dcorr s t k
def dΦ (P : ℝ) (Q : V) (D : ℝ) :=
  q.dc s*P + q.c*(t.A+D) - (⟪q.dH s,Q⟫+⟪q.H,t.B⟫) + q.dcorr t s k

def twist :=
  q.db s*q.pair t - q.db t*q.pair s +
    q.b*(⟪s.U q.Z+q.U (q.dz s),q.dz t⟫-⟪t.U q.Z+q.U (q.dz t),q.dz s⟫)

/-- Difference between the flux derivative and the time derivative. -/
def charge (P : ℝ) (Q : V) (D : ℝ) :=
  q.c*D + q.dc s*P - ⟪q.dH s,Q⟫ - q.dc t*q.A + ⟪q.dH t,q.B⟫ + q.twist s t

theorem reduce (P : ℝ) (Q : V) (D : ℝ) :
    q.dΦ s t k P Q D - q.di s t k = q.charge s t P Q D := by
  unfold dΦ di charge dcorr dpair twist
  rw [q.mixed t s k]
  ring

theorem I_eq (d : ⟪q.Z,q.B⟫ = q.A) :
    q.I s = χ q.σ*q.A + q.b*q.pair s := by
  rw [I,c,H,real_inner_smul_left,d,correction]
  ring

theorem off (a : 2*width < q.σ) :
    q.b = 0 ∧ q.g = 0 ∧ q.c = 0 ∧ q.H = 0 ∧
    q.db s = 0 ∧ q.dg s = 0 ∧ q.dc s = 0 ∧ q.dH s = 0 := by
  simp [c,H,dH,dc,dg,db,g,b,sχ_hi a,bχ_hi a,χ_hi a]

theorem quiet_zone (a : q.σ < width) :
    q.b = 0 ∧ q.g = 0 ∧ q.c = 1 ∧ q.H = 0 ∧
    q.db s = 0 ∧ q.dg s = 0 ∧ q.dc s = 0 ∧ q.dH s = 0 := by
  simp [c,H,dH,dc,dg,db,g,b,sχ_lo a,bχ_lo a,χ_lo a]

end Data

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data
variable (q s t k : Data V)

theorem twist_move (v : ℝ) : q.twist s (t.transport s v) = q.twist s t := by
  simp only [twist,db,pair,q.dz_trans]
  simp only [transport,sub_apply,smul_apply,map_sub,map_smul,
    inner_sub_left,inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem dc_move (v : ℝ) : q.dc (t.transport s v) = q.dc t - v*q.dc s := by
  simp only [dc,dg,db,q.dz_trans,inner_sub_right,real_inner_smul_right]
  ring

theorem dH_move (v : ℝ) : q.dH (t.transport s v) = q.dH t - v • q.dH s := by
  simp only [dH,dg,db,q.dz_trans,inner_sub_right,real_inner_smul_right]
  module

theorem charge_move (v P : ℝ) (Q : V) (D : ℝ) :
    q.charge s (t.transport s v) (P-v*q.A) (Q-v • q.B) D = q.charge s t P Q D := by
  rw [charge,q.twist_move,q.dc_move,q.dH_move,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,charge]
  ring

theorem move_corr (v : ℝ) :
    q.correction (t.transport s v) = q.correction t - v*q.correction s := by
  simp only [correction,pair,q.dz_trans,inner_sub_right,real_inner_smul_right]
  ring

theorem flux_move (v P : ℝ) (Q : V) :
    q.Φ (t.transport s v) (P-v*q.A) (Q-v • q.B) = q.Φ t P Q - v*q.I s := by
  rw [Φ,q.move_corr,inner_sub_right,real_inner_smul_right,Φ,I]
  ring

def skew := biv (q.U q.Z) q.Z

theorem twist_eq (a : Anti q.U) (e : s.U = q.C) :
    q.twist s t = q.b*(⟪q.C q.Z,q.dz t⟫ - ⟪t.U q.Z,q.dz s⟫ -
      2*⟪q.U (q.dz t),q.dz s⟫) -
      2*bendχ q.σ*⟪q.skew (q.dz t),q.dz s⟫ := by
  simp only [twist,db,pair,skew,biv_apply,e,inner_add_left,inner_sub_left,
    real_inner_smul_left]
  rw [a (q.dz s) (q.dz t)]
  ring

theorem exact_charge (a : Anti q.U) (e : s.U = q.C) (d : ⟪q.Z,q.B⟫ = q.A)
    (z : q.σ = ‖q.Z‖^2) (P : ℝ) (Q : V) (D : ℝ) :
    q.charge s t P Q D = q.c*D + q.dc s*P - ⟪q.dH s,Q⟫ +
      q.b*(⟪q.defect q.Z,q.dz t⟫ - ⟪t.U q.Z,q.dz s⟫ - 2*⟪q.U (q.dz t),q.dz s⟫) -
      2*bendχ q.σ*⟪q.skew (q.dz t),q.dz s⟫ := by
  rw [charge,q.twist_eq s t a e,dc,dc,dH,dH,defect,sub_apply,biv_apply,
    inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm q.Z q.B,d]
  simp only [g,inner_add_left,real_inner_smul_left,d,z,real_inner_comm q.B (q.dz t)]
  ring

end Data

end

end LengthGrowth.Scale
