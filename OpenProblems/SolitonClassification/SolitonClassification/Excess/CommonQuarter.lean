import SolitonClassification.Excess.StressTrials
import SolitonClassification.Limits.FirstContact

/-! # Extend the comparison interval using the marked maximum on both sides -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

theorem cos_fall (t : X<π/2) (i : x ∈ Icc 0 X) : cos X≤cos x :=
  Real.cos_le_cos_of_nonneg_of_le_pi i.1 (by linarith only [pi_pos,t]) i.2

theorem half_sin (a : 0≤x) (b : x≤π/2) : x/2≤sin x := by
  have p : 1/2≤2/π := by rw [le_div_iff₀ pi_pos];linarith only [Real.pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right p a,Real.mul_le_sin a b]

theorem continue_central (f : Limited d) (t : X<π/2) (k : 2*d.κ≤cos X)
    (h : ∀ x ∈ Ioc 0 X, Central d x → cos x/2<d.r x) : Central d X := by
  have step (x) (i : x ∈ Icc 0 X) : d.κ≤cos x/2 := by
    linarith only [cos_fall t i,k]
  have j : ∀ x ∈ Icc 0 X, cos x/2≤d.r x := by
    by_contra! w
    obtain ⟨s,y,m⟩ := w
    have c : Continuous (fun x => d.r x-cos x/2) :=
      d.r_c.sub (Real.continuous_cos.div_const _)
    obtain ⟨x,i,b,l⟩ := first_low (η:=0) (s:=0) (t:=X) c
      ⟨s,y,sub_nonpos.mpr m.le⟩
    have u : 0<x := i.1.lt_of_ne (by intro e;subst x;norm_num at b)
    have r (z) (a : z ∈ Icc 0 x) : cos z/2≤d.r z :=
      sub_nonneg.mp (l.resolve_left u.ne z a)
    exact (h x ⟨u,i.2⟩ ⟨i.2.trans_lt t,f,
      fun z a => (step z ⟨a.1,a.2.trans i.2⟩).trans (r z a),r⟩).not_ge (sub_nonpos.mp b)
  exact ⟨t,f,fun x i => (step x i).trans (j x i),j⟩

theorem free_lower (d : Dial) (x : ℝ) :
    cos x-(d.U 0).re*sin x ≤ d.r x+‖d.V x-vel0 (d.U 0) x‖ := by
  rw [←vel0_re,←d.V_norm,norm_sub_rev]
  exact (Complex.re_le_norm _).trans (by
    conv_lhs => rw [←sub_add_cancel (vel0 (d.U 0) x) (d.V x)]
    rw [add_comm]
    exact norm_add_le _ _)

end

/-! ## A one-sided bound at scale delta from the global maximum -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

/-- One constant controls the starting data and the free comparison.
The transverse displacement is unrestricted. -/
structure Coarse (d : Dial) (C δ : ℝ) : Prop where
  limited : Limited d
  large : 1≤C
  floor : d.κ=δ
  fine : 100*C*δ<1
  cap : ∀ t, ‖d.U t‖≤C
  errors : ∀ {X : ℝ}, Central d X → 0<X → ∀ x ∈ Icc 0 X,
    ‖d.V x-vel0 (d.U 0) x‖ ≤ 2*C*δ*x+C*δ^3/cos x^2 ∧
    ‖d.U x-pos0 (d.U 0) x‖ ≤ 8*C*δ+C*δ^3/cos x

namespace Coarse
variable (f : Coarse d C δ)
include f

theorem pos : 0<δ := f.floor ▸ d.pos
theorem cp : 0<C := zero_lt_one.trans_le f.large
theorem small : δ<1/100 := by
  linarith only [f.fine,mul_le_mul_of_nonneg_right f.large f.pos.le]

theorem tiny (i : x ∈ Icc 0 δ) : x<π/2 ∧ 1/2≤cos x := by
  have a := i.2.trans_lt f.small
  have b := i.1
  exact ⟨by linarith only [a,pi_gt_three],
    by nlinarith only [one_sub_sq_div_two_le_cos (x:=x),mul_nonneg b (sub_nonneg.mpr a.le),a]⟩

theorem tiny_error (h : Central d x) (i : x ∈ Ioc 0 δ) :
    ‖d.V x-vel0 (d.U 0) x‖≤3*C*δ^2 := by
  have u := f.pos
  have q := f.cp
  have k := (f.tiny ⟨i.1.le,i.2⟩).2
  have j : δ≤cos x^2 := by nlinarith only [k,f.small]
  have r : C*δ^3/cos x^2 ≤ C*δ^2 := by
    rw [div_le_iff₀ (by nlinarith only [k] : 0<cos x^2)]
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : 0≤C*δ^2)]
  refine (f.errors h i.1 x (right_mem_Icc.mpr i.1.le)).1.trans ?_
  linarith only [r,mul_le_mul_of_nonneg_left i.2 (by positivity : 0≤C*δ)]

theorem at_scale : Central d δ := by
  have u := f.pos
  have m := f.small
  have p := f.cp
  obtain ⟨s,g⟩ := f.tiny (right_mem_Icc.mpr u.le)
  refine continue_central f.limited s (by rw [f.floor];linarith only [m,g]) ?_
  intro x i h
  have r := (f.tiny ⟨i.1.le,i.2⟩).2
  have j := quarter_sin i.1.le (i.2.trans_lt s)
  have a := (Complex.re_le_norm _).trans (f.cap 0)
  have v := mul_le_mul a ((Real.sin_le i.1.le).trans i.2) j p.le
  linarith only [free_lower d x,f.tiny_error h i,v,r,f.fine,
    mul_le_mul_of_nonneg_left (show δ≤1 by linarith only [m]) (by positivity : 0≤C*δ)]

theorem one_side : -(d.U 0).re ≤ 7*C*δ := by
  have u := f.pos
  have i := f.at_scale
  have j := f.tiny_error i (right_mem_Ioc.mpr u)
  by_contra! w
  have v := f.cp
  have k := mul_le_mul_of_nonneg_left (half_sin u.le i.small.le)
    (show 0≤ -(d.U 0).re from (by positivity : 0≤7*C*δ).trans w.le)
  linarith only [j,d.r_le δ,free_lower d δ,k,one_sub_sq_div_two_le_cos (x:=δ),
    mul_le_mul_of_nonneg_right f.large (sq_nonneg δ),mul_lt_mul_of_pos_right w u]
end Coarse

end

/-! ## Continuation to a fixed multiple of the boundary scale -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

theorem cube_over_square (a : 0<δ) (p : 0≤C) (l : δ≤x) :
    C*δ^3/x^2≤C*δ := by
  have i := a.trans_le l
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le l 2)
    (by positivity : 0≤C*δ)]

theorem cube_over (a : 0<δ) (p : 0≤C) (l : δ≤x) :
    C*δ^3/x≤C*δ^2 := by
  rw [div_le_iff₀ (a.trans_le l)]
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0≤C*δ^2)]

namespace Coarse
variable (f : Coarse d C δ)
include f

theorem basic (h : Central d X) (t : 0<X) (i : x ∈ Icc 0 X) (v : δ≤cos x) :
    ‖d.V x-vel0 (d.U 0) x‖≤5*C*δ ∧ ‖d.U x-pos0 (d.U 0) x‖≤9*C*δ := by
  have u := f.pos
  have p := f.cp
  obtain ⟨a,b⟩ := f.errors h t x i
  exact ⟨by linarith only [a,cube_over_square u p.le v,
      mul_le_mul_of_nonneg_left (quarter_bound (i.2.trans_lt h.small)) (by positivity : 0≤C*δ)],
    by linarith only [b,cube_over u p.le v,mul_le_mul_of_nonneg_left (show δ≤1 by linarith only [f.small]) (by positivity : 0≤C*δ)]⟩

theorem extend (t : X<π/2) (k : 30*C*δ≤cos X) (j : (d.U 0).re≤7*C*δ) :
    Central d X := by
  have u := f.pos
  have p := f.cp
  have w := mul_le_mul_of_nonneg_right f.large u.le
  refine continue_central f.limited t (by rw [f.floor];linarith only [k,w,u]) ?_
  intro x i h
  have l := k.trans (cos_fall t ⟨i.1.le,i.2⟩)
  have v := f.basic h i.1 (right_mem_Icc.mpr i.1.le) (by linarith only [l,w,u])
  have e := mul_le_mul j (sin_le_one x) (quarter_sin i.1.le h.small) (by positivity)
  linarith only [u,l,v.1,e,w,free_lower d x]

end Coarse

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.continue_central
#print axioms ClosedSimilarity.Limits.Excess.Coarse.at_scale
#print axioms ClosedSimilarity.Limits.Excess.Coarse.one_side
#print axioms ClosedSimilarity.Limits.Excess.Coarse.basic
#print axioms ClosedSimilarity.Limits.Excess.Coarse.extend
