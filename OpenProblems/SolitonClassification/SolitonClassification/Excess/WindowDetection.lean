import SolitonClassification.Excess.ObservationScale

/-! # Detection of excessive turning and transverse load at the observation scale -/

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

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


theorem turning_bound (o : Spiral.Start z) (a : 0≤t) (b : t≤1) :
    ‖z.T t-z.T 0‖ ≤ 4*z.h*t := by
  have m := z.hp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f:=z.T)
    (f':=fun s => ↑z.h*↑(z.K s)*Complex.I*z.T s)
    (fun s _ => (z.dT s).hasDerivWithinAt) (a:=0) (b:=t) (C:=4*z.h) ?_ t ⟨a,le_rfl⟩
  · rwa [sub_zero] at h
  intro s i
  have u : |s|≤1 := (abs_of_nonneg i.1).le.trans (i.2.le.trans b)
  have k : |z.K s|≤4 := by
    refine (z.K_bound _).trans ?_
    have g : z.w s≤8 := (o.stress_bound s).trans (by nlinarith [abs_nonneg s])
    nlinarith only [g,z.r_sq s]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,z.unit,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos m,mul_one,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_right k m.le

theorem linear_error (o : Spiral.Start z) (a : 0≤t) (b : t≤1) :
    ‖z.Y t-z.Y 0-(t:ℂ)*z.T 0‖ ≤ 4*z.h*t*t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun s => z.Y s-(s:ℂ)*z.T 0) (f':=fun s => z.T s-z.T 0)
    (a:=0) (b:=t) (C:=4*z.h*t) ?_ ?_ t ⟨a,le_rfl⟩
  · simpa only [Complex.ofReal_zero,zero_mul,sub_zero,sub_right_comm (z.Y t) _ (z.Y 0)] using h
  · intro s _
    have v := (z.dY s).sub ((Complex.ofRealCLM.hasDerivAt).mul_const (z.T 0))
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at v
    exact v.hasDerivWithinAt
  intro s i
  exact (turning_bound o i.1 (i.2.le.trans b)).trans
    (mul_le_mul_of_nonneg_left i.2.le (mul_nonneg (by norm_num) z.hp.le))

end Local

end

/-! ## Any fixed discrepancy on a nearly straight arc forces an unbounded local rate -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


namespace Test
variable (f : Test P y E δ)
include f

theorem escape (l : 0<ε) (d : ∀ n, ε ≤ dist ((P n).T (y n)) E) :
    Tendsto (fun n => (field P y n).h) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let H := max 1 M
  have a : 0<H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t := min 1 (min δ (ε/(8*H)))
  have b := f.positive
  have c : 0<t := by unfold t;positivity
  have i : t≤1 := min_le_left _ _
  have j : t≤δ := (min_le_right _ _).trans (min_le_left _ _)
  have k : t≤ε/(8*H) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at k
  filter_upwards [f.starts,Metric.tendsto_nhds.mp (f.straight t (by rwa [abs_of_pos c]))
    (t*ε/2) (by positivity)] with n o r
  by_contra! w
  have h : (field P y n).h≤H := w.le.trans (le_max_right _ _)
  let z := field P y n
  have u : ‖z.Y t-z.Y 0-(t:ℂ)*z.T 0‖≤t*ε/2 := by
    refine (linear_error o c.le i).trans ?_
    linarith only [mul_le_mul_of_nonneg_left k c.le,mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  rw [dist_eq_norm] at r
  have v : t*‖z.T 0-E‖<t*ε := by
    have m := norm_sub_le (z.Y t-z.Y 0-(t:ℂ)*E) (z.Y t-z.Y 0-(t:ℂ)*z.T 0)
    rw [show z.Y t-z.Y 0-(t:ℂ)*E-(z.Y t-z.Y 0-(t:ℂ)*z.T 0)=(t:ℂ)*(z.T 0-E) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c] at m
    exact m.trans_lt (by change ‖z.Y t-z.Y 0-(t:ℂ)*E‖<_ at r;linarith only [r,u])
  have e := lt_of_mul_lt_mul_left v c.le
  have m := d n
  rw [dist_eq_norm,←speed_zero] at m
  exact e.not_ge m
end Test
end Local

end

/-! ## Detection of a transverse load at the observation scale -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


theorem detect {θ : ℝ} (t : 0<θ) (e : 0<ε) :
    ∃ δ>0, ∃ B, ∀ (p : Profile) (u x : ℝ), Spiral.Start (inspect p u) → |x|≤1 →
      B≤(inspect p u).h → θ ≤ |(inspect p u).F x| →
      ∃ v, |v-x| ≤ ε ∧ δ < (inspect p u).w v := by
  have l : (0:ℝ)<6 := by norm_num
  obtain ⟨μ,g,R,h,f⟩ := local_stress (div_pos t l) (div_pos e l)
  refine ⟨μ*θ^2,by positivity,(R/θ)^2,fun p a x y b₀ i j => ?_⟩
  let L := width p a
  have hp : 0<L := pos p a
  have u : R/θ ≤ L := (sq_le_sq₀ (div_pos h t).le hp.le).mp i
  let z := inspect p a
  have b : θ ≤ ‖z.D*z.Y x‖ := by rw [norm_mul];exact j.trans (z.F_bound x)
  have k : ‖z.D*z.Y x‖ ≤ 6 := by
    rw [norm_mul]
    have w : ‖z.Y x‖ ≤ 3 := (y.point_bound x).trans (by linarith only [b₀])
    exact (mul_le_mul y.unit w (norm_nonneg _) (by norm_num)).trans (by norm_num)
  let r := p.loadAt (spot a L x)
  have eqr : r=L*‖z.D*z.Y x‖ := load p a L hp x
  have m : L*θ ≤ r := by
    rw [eqr]
    exact mul_le_mul_of_nonneg_left b hp.le
  have n : r ≤ L*6 := by
    rw [eqr]
    exact mul_le_mul_of_nonneg_left k hp.le
  have o : R≤r := ((div_le_iff₀ t).mp u).trans m
  change θ ≤ |p.c.force (spot a L x)/L| at j
  rw [abs_div,abs_of_pos hp,le_div_iff₀ hp] at j
  have d : θ/6*r ≤ |p.c.force (spot a L x)| := by
    rw [div_mul_eq_mul_div,div_le_iff₀ l]
    linarith [mul_le_mul_of_nonneg_left n t.le,mul_le_mul_of_nonneg_right j l.le]
  obtain ⟨s,v,w⟩ := f p (spot a L x) r rfl o d
  let y := (s-a)/L
  have eq : spot a L y = s := by unfold spot y;rw [mul_div_cancel₀ _ hp.ne'];ring
  refine ⟨y,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    rw [←abs_of_pos hp,←abs_mul]
    have z : L*(y-x)=s-spot a L x := by rw [←eq,spot,spot];ring
    rw [z,abs_of_pos hp]
    apply v.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ l]
    linarith [mul_le_mul_of_nonneg_left n e.le]
  · rw [inspect,weight,eq,lt_div_iff₀ (sq_pos_of_pos hp)]
    refine lt_of_le_of_lt ?_ w
    rw [mul_assoc,←mul_pow,mul_comm θ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hp t).le m 2) g.le


end Local

end

/-! ## Local convergence of the normal load on a stress-free segment -/

section

variable {e s t x b κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


namespace Test
variable (f : Test P y E δ)
include f

variable (a : Convergence (field P y) Y W)
include a

theorem no_force (h : ∀ᶠ s in 𝓝 (0:ℝ), W s=0) :
    Tendsto (fun q => (field P y q.1).F q.2) (focus 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro θ ht
  obtain ⟨r,l,z⟩ := Metric.eventually_nhds_iff_ball.mp h
  have j : 0<r/3 := by positivity
  obtain ⟨δ,d,B,det⟩ := detect ht j
  have w : TendstoUniformlyOn (fun n => (field P y n).W) (fun _ => 0) atTop
      (Metric.closedBall (0:ℝ) (r/3+r/3)) := by
    refine uniform_from_subsequences (isCompact_closedBall _ _) continuous_const fun u hu =>
      ⟨id,tendsto_id,fun t ht => ?_⟩
    have k := (a.reindex hu).stress t
    rw [z t (Metric.mem_ball.mpr (by linarith only [Metric.mem_closedBall.mp ht,l]))] at k
    exact k
  have u := Metric.tendstoUniformlyOn_iff.mp
    w δ d
  have v : ∀ᶠ q in focus 0,
      (B ≤ (field P y q.1).h ∧ ∀ v ∈ Metric.closedBall 0 (r/3+r/3),
        dist 0 ((field P y q.1).W v) < δ) ∧ q.2 ∈ Metric.ball 0 (r/3) :=
    (tendsto_fst.eventually ((a.fast.eventually_ge_atTop B).and u)).and
      (tendsto_snd.eventually (Metric.ball_mem_nhds 0 j))
  have g : ∀ᶠ q in focus (0:ℝ), Spiral.Start (field P y q.1) ∧ |q.2|≤1 := by
    have i : ∀ᶠ t in 𝓝 (0:ℝ), |t|≤1 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
      simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp ht).le
    exact (tendsto_fst.eventually f.starts).and (tendsto_snd.eventually i)
  filter_upwards [v,g] with q hq gq
  rw [Real.dist_eq,sub_zero]
  by_contra! k
  obtain ⟨y,hy,gy⟩ := det _ _ _ gq.1 gq.2 hq.1.1 k
  rw [←Real.dist_eq] at hy
  have i : dist y 0 ≤ r/3+r/3 := (dist_triangle y q.2 0).trans
    (add_le_add hy (Metric.mem_ball.mp hq.2).le)
  have t := hq.1.2 y (Metric.mem_closedBall.mpr i)
  rw [dist_zero_left] at t
  exact gy.not_ge t.le

end Test
end Local

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Local.turning_bound
#print axioms ClosedSimilarity.Limits.Excess.Local.linear_error
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.escape
#print axioms ClosedSimilarity.Limits.Excess.Local.detect
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.no_force
