import Migration.Density.Primitive

/-! Absorption at small rescaled widths and the full height bound. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase
open Real Transport Peaks
variable {o : Phase} {μ N H : ℝ}

theorem Major.peak_term (s : o.Major μ N H) (rc : Continuous o.r) (x : ℝ) :
    ‖2*o.d*o.r x+o.G x‖ ≤ N*(μ+1/(|sin x|+o.d))+
      84096*H*(μ+o.d/(|sin x|+o.d)^2) := by
  have pm := s.pm
  have pd := o.pos
  have hh := s.ph
  refine (norm_add_le _ _).trans ?_
  rw [add_comm (N*_)]
  refine add_le_add ?_ (s.G x)
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pd]
  change _ ≤ 84096*H*(μ+o.d/o.radius x^2)
  have pr := o.radius_pos x
  have b := s.quotient rc x
  rw [rad_eq] at b
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pr)
  rw [mul_assoc (84096*H),add_mul,div_mul_cancel₀ _ (sq_pos_of_pos pr).ne']
  linarith [mul_le_mul_of_nonneg_left b pd.le,
    mul_le_mul_of_nonneg_right (o.radius_term x) (show 0≤μ*H*o.radius x by positivity)]

theorem Major.peak_height (s : o.Major μ N H) (rc : Continuous o.r) (x : ℝ) :
    μ*‖o.y x‖+‖o.z x‖ ≤ 560*cost o.d*N+47093760*H := by
  have h := Peaks.estimate (F:=fun t => 2*o.d*o.r t+o.G t) s.hz s.m
    s.toData.one o.pos o.small s.pn (show 0≤84096*H from mul_nonneg (by norm_num) s.ph)
    s.py s.pz o.dy o.dz (s.peak_term rc) x
  linarith

theorem Data.maximum (s : o.Data μ N) :
    ∃ q, ∀ x, μ*‖o.y x‖+‖o.z x‖ ≤ μ*‖o.y q‖+‖o.z q‖ := by
  let a (x : ℝ) := μ*‖o.y x‖+‖o.z x‖
  have p : Function.Periodic a (2*π) :=
    fun x => by simp only [a,s.py x,s.pz x]
  have c : Continuous a := continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_const.mul (o.dy x).continuousAt.norm).add (o.dz x).continuousAt.norm
  obtain ⟨_,⟨q,rfl⟩,e⟩ := (p.compact_of_continuous (by positivity) c).exists_isMaxOn
    (range_nonempty a) continuous_id.continuousOn
  exact ⟨q,fun x => e (mem_range_self x)⟩
end Phase

end

section

namespace Phase
open Real Peaks
variable {o : Phase} {μ N : ℝ}

theorem Data.low (s : o.Data μ N) (rc : Continuous o.r) (h : μ*o.d≤1/100000000) :
    ∀ x, μ*‖o.y x‖+‖o.z x‖ ≤ 100000000*cost o.d*N := by
  obtain ⟨q,mx⟩ := s.maximum
  let T := μ*‖o.y q‖+‖o.z q‖
  have pm := s.pm
  have pd := o.pos
  have pn := s.pn
  have p : 0≤T := by unfold T; positivity
  have b : o.Major μ N (N+μ*o.d*T) := by
    refine ⟨s,le_add_of_nonneg_right (by positivity),fun x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (mx x) (mul_pos pm pd).le).trans ?_
    exact (le_add_of_nonneg_left pn).trans
      (le_mul_of_one_le_left (show 0≤N+μ*o.d*T by positivity)
        (le_add_of_nonneg_right (mul_pos pm pd).le))
  have w : T ≤ 560*cost o.d*N+47093760*(N+μ*o.d*T) := b.peak_height rc q
  have e := mul_le_mul_of_nonneg_right h p
  intro x
  refine (mx x).trans ?_
  change T ≤ _
  linarith [mul_le_mul_of_nonneg_right (cost_ge pd o.small) pn]
end Phase

end

section

namespace Phase
open Real Peaks
variable {o : Phase} {μ N : ℝ}

def heightC := (100000000:ℝ)+√(2*|highConstant 10000000000000000|)

theorem height_large : 100000000 ≤ heightC := le_add_of_nonneg_right (sqrt_nonneg _)

theorem Data.height (s : o.Data μ N) (rc : Continuous o.r)
    (small : o.d≤1/200000000) (x : ℝ) :
    μ*‖o.y x‖+‖o.z x‖ ≤ heightC*cost o.d*N := by
  have pm := s.pm
  have pd := o.pos
  have pn := s.pn
  have c := cost_ge pd o.small
  have hc := height_large
  by_cases e : μ*o.d≤1/100000000
  · refine (s.low rc e x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (le_trans zero_le_one c)) pn
  have lower : 2≤μ^2 := by
    have h : 2≤μ := by linarith [mul_le_mul_of_nonneg_left small pm.le]
    nlinarith
  let t : ℝ := 10000000000000000
  have hd : 1 ≤ t*(μ*o.d)^2 := by
    have w : 1/100000000≤μ*o.d := le_of_not_ge e
    unfold t
    linarith [pow_le_pow_left₀ (by norm_num) w 2]
  have b := s.uniform (show 1≤t by unfold t;norm_num) hd lower x
  have q : (μ*‖o.y x‖+‖o.z x‖)^2 ≤ (√(2*|highConstant t|)*N)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (μ*‖o.y x‖-‖o.z x‖),
      mul_le_mul_of_nonneg_right (le_abs_self (highConstant t)) (sq_nonneg N)]
  refine ((sq_le_sq₀ (by positivity) (by positivity)).mp q).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (show (0:ℝ)≤100000000 by norm_num)).trans
      (le_mul_of_one_le_right (show 0≤heightC by linarith) c)) pn

theorem Data.major (s : o.Data μ N) (rc : Continuous o.r)
    (small : o.d≤1/200000000) : o.Major μ N (heightC*cost o.d*N) := by
  have c := cost_ge o.pos o.small
  have hc : 1≤heightC := by linarith [height_large]
  have n : N ≤ heightC*cost o.d*N :=
    le_mul_of_one_le_left s.pn (one_le_mul_of_one_le_of_one_le hc c)
  refine ⟨s,n,fun x => ?_⟩
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (s.height rc small x) (by have := s.pm; positivity)
    (by have := s.pm; have := o.pos; positivity)

end Phase

end

end MigrationGeometry.Density
