import Migration.Density.Height

/-! The complete uniform a priori estimate. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase
open Real Transport
variable {o : Phase} {μ N H : ℝ}

theorem Major.near (s : o.Major μ N H) (rc : Continuous o.r)
    {x : ℝ} (h : μ*o.radius x≤1) :
    o.radius x * ‖o.b x‖ ≤ 85556*H := by
  have pm := s.pm
  have pr := o.radius_pos x
  have pp := o.pos
  have hh := s.ph
  have a : o.radius x ≤ 1/μ+o.d :=
    (le_div_iff₀ pm |>.mpr (by rwa [mul_comm] : o.radius x*μ≤1)).trans
      (le_add_of_nonneg_right pp.le)
  have v : ‖si x‖≤o.radius x := by
    rw [norm_si]
    exact le_add_of_nonneg_right pp.le
  have l := s.quotient rc x
  rw [rad_eq] at l
  rw [o.trace]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) pr.le).trans ?_
  rw [norm_mul]
  linarith [s.shift_bound, mul_le_mul_of_nonneg_right a (norm_nonneg o.a),
    mul_le_mul_of_nonneg_right v (show 0≤o.radius x*‖o.r x‖ by positivity),
    mul_le_mul_of_nonneg_right h hh]

theorem shape_factor (o : Phase) (x : ℝ) : ‖(1-(o.d:ℂ)^2)*(co x^2-si x^2)‖ ≤ 2 := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_k o)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_pow,norm_si]
  nlinarith [norm_co x,norm_nonneg (co x),abs_sin_le_one x,abs_nonneg (sin x)]

theorem Major.first_pair (s : o.Major μ N H) (x : ℝ) :
    ‖(o.d:ℂ)*(si x*o.y x+co x*o.z x)‖ ≤ (1/μ+o.d)*H := by
  have m := s.pm
  have pd := o.pos
  have b : ‖si x*o.y x+co x*o.z x‖ ≤ μ*‖o.y x‖+‖o.z x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_si]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((abs_sin_le_one _).trans s.toData.one) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (norm_co x))
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos pd]
  apply le_of_mul_le_mul_left _ m
  rw [←mul_assoc,←mul_assoc μ (1/μ+o.d),mul_add μ (1/μ),mul_div_cancel₀ _ m.ne']
  exact (mul_le_mul_of_nonneg_left b (mul_pos m pd).le).trans (s.small_height x)
end Phase

end

section

namespace Phase
open Real Transport
variable {o : Phase} {μ N H : ℝ}

theorem Major.flux_far (s : o.Major μ N H) {x : ℝ} (h : 1≤μ*o.radius x) :
    ‖o.R x‖≤144*o.radius x*H := by
  have e := s.toData.transport x
  rw [rad_eq] at e
  apply le_of_mul_le_mul_left _ s.pm
  linarith [e.1,mul_le_mul_of_nonneg_right h s.pn,
    mul_le_mul_of_nonneg_right s.nh (zero_le_one.trans h)]

theorem Major.harmonic_far (s : o.Major μ N H) {x : ℝ} (h : 1≤μ*o.radius x) :
    ‖o.A‖ ≤ 584*o.radius x*H := by
  have m := s.pm
  have p := o.pos
  apply le_of_mul_le_mul_left _ m
  linarith [s.A,show 0≤μ^2*o.d*‖o.A‖ by positivity,mul_le_mul_of_nonneg_right h s.ph]

theorem Major.far (s : o.Major μ N H) {x : ℝ} (h : 1≤μ*o.radius x) :
    o.radius x*‖o.b x‖ ≤ 5256*H := by
  have pm := s.pm
  have pr := o.radius_pos x
  have eq : wm o.d x*o.b x= -((o.d:ℂ)*(si x*o.y x+co x*o.z x))-
      (1-(o.d:ℂ)^2)*(co x^2-si x^2)*o.A-o.R x := by unfold R; ring
  have a : mass o.d x*‖o.b x‖≤1314*o.radius x*H := by
    rw [←abs_of_pos (o.pos_m x),←Real.norm_eq_abs,←Complex.norm_real,cast_mass,
      ←norm_mul,eq]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    rw [norm_neg,norm_mul ((1-(o.d:ℂ)^2)*(co x^2-si x^2))]
    have l : 1/μ≤o.radius x := (div_le_iff₀ pm).mpr (by rwa [mul_comm])
    linarith [s.flux_far h,s.harmonic_far h,s.first_pair x,
      mul_le_mul_of_nonneg_right (o.radius_term x) s.ph,
      mul_le_mul_of_nonneg_right l s.ph,
      mul_le_mul_of_nonneg_right (shape_factor o x) (norm_nonneg o.A)]
  apply le_of_mul_le_mul_left _ pr
  linarith [mul_le_mul_of_nonneg_right (o.mass_lower x) (norm_nonneg (o.b x))]

theorem Major.density (s : o.Major μ N H) (rc : Continuous o.r) (x : ℝ) :
    o.radius x*‖o.b x‖ ≤ 85556*H := by
  rcases le_total (μ*o.radius x) 1 with h|h
  · exact s.near rc h
  · linarith [s.far h,s.ph]
end Phase

end

section

namespace Phase
open Real Transport
variable {o : Phase} {μ N H : ℝ}

theorem Major.flux_radius (s : o.Major μ N H) (rc : Continuous o.r) (x : ℝ) :
    ‖2*o.d*o.r x+o.G x‖ ≤ 84097*H*(μ+1/o.radius x) := by
  have m := s.pm
  have p := o.radius_pos x
  have l : o.d/o.radius x^2 ≤ 1/o.radius x := by
    rw [div_le_div_iff₀ (sq_pos_of_pos p) p]
    linarith [mul_le_mul_of_nonneg_right (o.radius_term x) p.le]
  have t := s.peak_term rc x
  change _ ≤ N*(μ+1/o.radius x)+84096*H*(μ+o.d/o.radius x^2) at t
  linarith [mul_le_mul_of_nonneg_left l s.ph,
    mul_le_mul_of_nonneg_right s.nh (show 0≤μ+1/o.radius x by positivity)]

theorem Major.curvature (s : o.Major μ N H) (rc : Continuous o.r)
    {x : ℝ} (h : μ*‖o.y x‖+‖o.z x‖≤H) :
    ‖deriv o.z x‖/(μ+1/o.radius x) ≤ 84099*H := by
  have m := s.pm
  have p := o.radius_pos x
  have hh := s.ph
  rw [(o.dz x).deriv,div_le_iff₀ (by positivity)]
  have a : ‖o.om+1‖≤2*μ^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    nlinarith [Root.norm s.hz s.m,s.toData.one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [s.flux_radius rc x,mul_le_mul_of_nonneg_right a (norm_nonneg (o.y x)),
    mul_le_mul_of_nonneg_left h m.le,show 0≤μ*‖o.z x‖ by positivity,
    show 0≤H*(1/o.radius x) by positivity]

end Phase

end

section

namespace Phase
open Real Transport Peaks

/-- The complete left side of the estimate at one point. -/
def size (o : Phase) (μ x : ℝ) :=
  μ*‖o.y x‖+‖o.z x‖+‖deriv o.z x‖/(μ+1/o.radius x)
    +o.radius x*‖o.b x‖+‖o.I x‖/rad μ o.d x+(1/μ+o.d)*‖o.a‖
    +o.radius x^2*‖o.r x‖/rad μ o.d x

variable {o : Phase} {μ N : ℝ}

theorem size_ge (o : Phase) {μ : ℝ} (pm : 0<μ) (x : ℝ) :
    μ*‖o.y x‖+‖o.z x‖+‖o.I x‖/rad μ o.d x+o.radius x*‖o.b x‖+
      o.radius x^2*‖o.r x‖/rad μ o.d x ≤ o.size μ x := by
  have p := o.radius_pos x
  have pd := o.pos
  unfold size
  linarith [show 0≤(1/μ+o.d)*‖o.a‖ by positivity,
    show 0≤‖deriv o.z x‖/(μ+1/o.radius x) by positivity]

/-- Uniform a priori estimate for the full singular system at all
temporal frequencies. No constant depends on the frequency or thickness. -/
theorem Data.resolvent (s : o.Data μ N) (rc : Continuous o.r)
    (small : o.d≤1/200000000) (x : ℝ) :
    o.size μ x ≤ (213820*heightC)*cost o.d*N := by
  have a := s.major rc small
  have b := s.height rc small x
  have p := rad_pos s.pm o.pos.le x
  have r := (div_le_iff₀ p).mpr (a.quotient rc x)
  have i := (div_le_iff₀ p).mpr (a.current x)
  unfold size
  linarith [a.density rc x,a.curvature rc b,a.shift_bound]

theorem uniform_resolvent :
    ∃ C d₀ : ℝ, 0<C ∧ 0<d₀ ∧ ∀ (w : Phase) (m n : ℝ), w.d≤d₀ → w.Data m n →
      Continuous w.r → ∀ x, w.size m x ≤ C*cost w.d*n := by
  refine ⟨213820*heightC,1/200000000,?_,by positivity,fun w m n a s rc => s.resolvent rc a⟩
  linarith [height_large]
end Phase

end

end MigrationGeometry.Density
