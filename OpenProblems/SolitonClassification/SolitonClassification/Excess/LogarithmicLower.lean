import SolitonClassification.Excess.LogarithmicArc
import SolitonClassification.Limits.ClosedPeriod
import SolitonClassification.Limits.MinimumPeriod

/-! # Uniform positive logarithmic excess for every closed period -/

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

variable {P : ℕ → Profile}

def chord (p : Profile) (C : ℝ) :=
  (p.slow.Y (rightTime p C)-p.slow.Y (-leftTime p C))*Peak.base p

theorem chord_norm (p : Profile) (C : ℝ) :
    ‖chord p C‖=dist (p.slow.Y (rightTime p C)) (p.slow.Y (-leftTime p C)) := by
  rw [chord,norm_mul,Peak.base_norm,mul_one,dist_eq_norm_sub]

theorem chord_le (i : spanTime p C≤p.length) : ‖chord p C‖≤p.length-spanTime p C := by
  have h := p.lipschitz (rightTime p C) (-leftTime p C+p.length)
  rw [p.closed _,Real.dist_eq,abs_of_nonpos (by unfold spanTime at i;linarith only [i] :
      rightTime p C-(-leftTime p C+p.length)≤0)] at h
  rw [chord_norm,spanTime]
  exact h.trans_eq (by ring)

namespace Stage
variable (f : Stage p C)
include f

theorem cut_eq (i : e^2=1) :
    (D:ℂ)*(f.side i).U (stopAngle p C)=
      (e:ℂ)*p.slow.Y (e*duration p C i)*Peak.base p := by
  rw [f.duration_eq,Dial.U,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr D_pos.ne')]
  rfl

theorem chord_eq :
    chord p C=(D:ℂ)*(f.side (e:=1) (by norm_num)).U (stopAngle p C)+
      (D:ℂ)*(f.side (e:= -1) (by norm_num)).U (stopAngle p C) := by
  rw [f.cut_eq,f.cut_eq,Complex.ofReal_neg,Complex.ofReal_one,one_mul,one_mul,
    neg_one_mul,neg_one_mul,chord,leftTime,rightTime]
  ring

theorem cut_radius (i : e^2=1) :
    ((f.side i).r (stopAngle p C))^2=p.slow.w (e*duration p C i) := by
  rw [Dial.r_sq,f.duration_eq]
  exact Peak.size p i _

theorem radius_eq (i : e^2=1) :
    D*‖(f.side i).U (stopAngle p C)‖=‖p.slow.Y (e*duration p C i)‖ := by
  have h := congrArg norm (f.cut_eq i)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,Peak.base_norm,abs_of_pos D_pos,
    show |e|=1 by rcases cases_sign i with rfl | rfl <;> norm_num,mul_one,one_mul] at h
  exact h

end Stage

end

/-! ## The complementary arc pays the full chord up to the smaller error -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

namespace Narrow
variable (f : Narrow p C)
include f

theorem chord_projection :
    2*D-2600*D*C^3*mesh p^2≤(chord p C).re := by
  have a := f.cut_real (e:=1) (by norm_num)
  have b := f.cut_real (e:= -1) (by norm_num)
  rw [f.chord_eq,←mul_add,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).1 D_pos.le,
    mul_le_mul_of_nonneg_left (abs_le.mp b).1 D_pos.le]

theorem chord_range : |‖chord p C‖-2*D|≤5000*D*C^3*mesh p^2 := by
  have h := f.cp
  have l := D_pos
  refine abs_le.mpr ⟨by linarith only [f.chord_projection,Complex.re_le_norm (chord p C),show 0≤D*C^3*mesh p^2 by positivity],?_⟩
  rw [f.chord_eq,←mul_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l]
  have a := f.cut_norm (e:=1) (by norm_num)
  have b := f.cut_norm (e:= -1) (by norm_num)
  have k := (norm_add_le _ _).trans (add_le_add a b)
  linarith only [mul_le_mul_of_nonneg_left k l.le]

theorem complement (i : spanTime p C≤p.length) :
    2*D-2600*D*C^3*mesh p^2 ≤ p.length-spanTime p C :=
  (f.chord_projection.trans (Complex.re_le_norm _)).trans (chord_le i)

theorem total_lower (i : spanTime p C≤p.length) :
    spanTime p C-2*halfTime-2600*D*C^3*mesh p^2 ≤ p.length-minLength := by
  unfold minLength
  linarith only [f.complement i]

end Narrow

end

/-! ## A bounded upper comparison forces convergence at leading order -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

def ratio (p : Profile) := (p.length-minLength)/gauge p

theorem ratio_eq (p : Profile) :
    ratio p=(p.c.period-minLength*p.A)*p.A^((1:ℝ)/3)/log p.A := by
  have u := p.Ap
  have m : p.length-minLength=(p.c.period-minLength*p.A)/p.A := by
    unfold Profile.length
    field_simp
  rw [ratio,m,div_div,physical_gauge,div_div_eq_mul_div]

theorem ratio_gt (i : 1<p.A) : b<ratio p ↔ minLength+b*gauge p < p.length := by
  rw [ratio,lt_div_iff₀ (gauge_pos i)]
  constructor <;> intro h <;> linarith only [h]

theorem critical_of_upper (i : Tendsto (fun n => (P n).H) atTop atTop)
    (h : ∀ᶠ n in atTop, (P n).length≤minLength+b*gauge (P n)) : Critical P := by
  have u : Tendsto (fun n => (P n).A) atTop atTop := Real.tendsto_sqrt_atTop.comp i
  refine ⟨u,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a l
    obtain ⟨R,k⟩ := lower_length l
    exact (i.eventually (eventually_ge_atTop R)).mono (fun n j => k _ j)
  · intro a l
    have k := ((gauge_zero u).const_mul b).const_add minLength
    rw [mul_zero,add_zero] at k
    filter_upwards [h,k.eventually_lt_const l] with n m j using m.trans_lt j

namespace Critical
variable (f : Critical P)
include f

theorem lower (v : b<logCoefficient) : ∀ᶠ n in atTop, b<ratio (P n) := by
  obtain ⟨C,h⟩ := f.narrow.exists
  have m := (mesh_negligible f.high).const_mul (2600*D*C^3)
  rw [mul_zero] at m
  have l := (f.span_asymptotic h).sub m
  rw [sub_zero] at l
  filter_upwards [h,f.fits h,l.eventually (lt_mem_nhds v),
    f.high.eventually (eventually_gt_atTop (1:ℝ))] with n j k w t
  rw [←mul_div_assoc,←sub_div] at w
  exact w.trans_le (div_le_div_of_nonneg_right (j.total_lower k.le) (gauge_pos t).le)

end Critical

end

/-! ## A positive logarithmic correction without any hypothesis on the length -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

/-- Uniform form of the sharp lower bound over every closed period. -/
theorem logarithmic_lower (h : b<logCoefficient) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → minLength+b*gauge p < p.length := by
  apply by_large_sequence
  intro P k j
  have f := critical_of_upper (b:=b) k (Eventually.of_forall fun n => le_of_not_gt (j n))
  obtain ⟨n,u,v⟩ := ((f.lower h).and (f.high.eventually (eventually_gt_atTop (1:ℝ)))).exists
  exact j n ((ratio_gt v).mp u)

theorem logarithmic_liminf (h : b<2*cStar^2/(3*omega0)) :
    ∃ A₀ : ℝ, 1<A₀ ∧ ∀ p : Profile, A₀≤p.A →
      b<(p.c.period-minLength*p.A)*p.A^((1:ℝ)/3)/log p.A := by
  obtain ⟨R,k⟩ := logarithmic_lower h
  refine ⟨max R 2,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro p y
  have t : 1<p.A := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_right R _).trans y)
  have i : R≤p.H := by
    rw [←p.A_sq]
    exact ((le_max_left _ _).trans y).trans (by nlinarith only [t])
  rw [←ratio_eq,ratio_gt t]
  exact k p i

theorem physical_lower (h : b<logCoefficient) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H →
      minLength*p.A+b*(log p.A/p.A^((1:ℝ)/3))<p.c.period := by
  obtain ⟨R,k⟩ := logarithmic_lower h
  refine ⟨R,fun p i => ?_⟩
  have t := (lt_div_iff₀ p.Ap).mp (k p i)
  rw [←physical_gauge]
  linarith only [t]

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Stage.chord_eq
#print axioms ClosedSimilarity.Limits.Excess.Stage.cut_radius
#print axioms ClosedSimilarity.Limits.Excess.Stage.radius_eq
#print axioms ClosedSimilarity.Limits.Excess.chord_le
#print axioms ClosedSimilarity.Limits.Excess.Narrow.chord_range
#print axioms ClosedSimilarity.Limits.Excess.Narrow.total_lower
#print axioms ClosedSimilarity.Limits.Excess.Critical.lower
#print axioms ClosedSimilarity.Limits.Excess.ratio_eq
#print axioms ClosedSimilarity.Limits.Excess.logarithmic_lower
#print axioms ClosedSimilarity.Limits.Excess.logarithmic_liminf
#print axioms ClosedSimilarity.Limits.Excess.physical_lower
