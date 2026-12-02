import LengthGrowth.ActualFlow.StripTurnCounting
import LengthGrowth.ActualFlow.DefectTurningGap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Complex MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem primitive_curvature_continuous (a : ℝ) : Continuous (fun s=>∫u in a..s,c.curvature u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (intervalIntegral.integral_hasDerivAt_right (c.curvature_continuous.intervalIntegrable a s)
    c.curvature_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    c.curvature_continuous.continuousAt).continuousAt

/-- The signed curvature of an actual Frenet arc detects a complete traversal
of its unit tangent; no monotonicity of curvature is assumed. -/
theorem covers_circle_of_curvature_turn {a b : ℝ} (ab : a≤b) {z : ℂ} (uz : ‖z‖=1)
    (full : 2*Real.pi≤|∫u in a..b,c.curvature u|) : c.CoversTangentCircle z a b := by
  intro w uw
  let V:=z*c.tangent a
  have nv : ‖V‖=1 := by simp only [V,norm_mul,uz,c.tangent_unit,one_mul]
  have vn : V≠0 := by intro e;rw [e,norm_zero] at nv;norm_num at nv
  let d:=-w/V
  have nd : ‖d‖=1 := by simp only [d,norm_div,norm_neg,nv,uw,div_one]
  have pol := Complex.norm_mul_exp_arg_mul_I d
  rw [nd] at pol
  simp only [Complex.ofReal_one,one_mul] at pol
  have dv : d*V= -w := div_mul_cancel₀ _ vn
  let θ:=fun s=>∫u in a..s,c.curvature u
  have θa : θ a=0 := by simp [θ]
  have cont : Continuous θ := c.primitive_curvature_continuous a
  have lo:= (Complex.neg_pi_lt_arg d).le
  have hi:= Complex.arg_le_pi d
  have target : ∃p∈Icc a b,(θ p=d.arg+Real.pi ∨ θ p=d.arg-Real.pi) := by
    rcases le_total 0 (θ b) with pos|neg
    · change 2*Real.pi≤|θ b| at full
      rw [abs_of_nonneg pos] at full
      obtain ⟨p,hp,e⟩:=intermediate_value_Icc ab cont.continuousOn
        (show d.arg+Real.pi∈Icc (θ a) (θ b) from ⟨by linarith,by linarith⟩)
      exact ⟨p,hp,Or.inl e⟩
    · change 2*Real.pi≤|θ b| at full
      rw [abs_of_nonpos neg] at full
      obtain ⟨p,hp,e⟩:=intermediate_value_Icc' ab cont.continuousOn
        (show d.arg-Real.pi∈Icc (θ b) (θ a) from ⟨by linarith,by linarith⟩)
      exact ⟨p,hp,Or.inr e⟩
  obtain ⟨p,hp,e⟩:=target
  have phase : Complex.exp ((θ p:ℂ)*I)= -d := by
    rcases e with e|e
    · rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,pol,Complex.exp_pi_mul_I]; ring
    · rw [e,Complex.ofReal_sub,sub_mul,Complex.exp_sub,pol,Complex.exp_pi_mul_I]; ring
  refine ⟨p,hp,?_⟩
  have eq:=c.tangent_eq_exp_integral_curvature a p
  change c.tangent p=Complex.exp ((θ p:ℂ)*I)*c.tangent a at eq
  rw [eq,phase]
  change z*(-d*c.tangent a)=w
  dsimp only [V] at dv
  linear_combination -dv

/-- Explicitly linear cost per net turn; additional oscillations of the tangent
and curvature are unrestricted. The proof partitions the actual curvature
primitive at level crossings, so the statement needs no supplied partition. -/
theorem curvature_turn_count_strip_cost {a b h : ℝ} (ab : a≤b) {z : ℂ}
    (uz : ‖z‖=1) (fit : ∀s∈Icc a b,|(z*c.curve s).im-h|≤1) (n : ℕ)
    (turn : n*(2*Real.pi)≤|∫s in a..b,c.curvature s|) :
    n*((1:ℝ)/2^160)≤∫s in a..b,c.force s^2 := by
  induction n generalizing b with
  | zero => simpa using intervalIntegral.integral_nonneg (μ:=volume) ab (fun s _=>sq_nonneg (c.force s))
  | succ n ih =>
    let θ:=fun r=>∫s in a..r,c.curvature s
    have θa : θ a=0 := by simp [θ]
    have γ : 0≤(n:ℝ)*(2*Real.pi) := by positivity
    have hθ : (n:ℝ)*(2*Real.pi)∈Icc |θ a| |θ b| := by
      constructor
      · simpa [θa] using γ
      · change _≤|∫s in a..b,c.curvature s|
        push_cast at turn
        linarith [Real.pi_pos]
    obtain ⟨v,hv,ev⟩:=intermediate_value_Icc ab (c.primitive_curvature_continuous a).abs.continuousOn hθ
    have early:=ih hv.1 (fun s hs=>fit s ⟨hs.1,hs.2.trans hv.2⟩) ev.ge
    have eq:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (c.curvature_continuous.intervalIntegrable a v) (c.curvature_continuous.intervalIntegrable v b)
    have tri:=abs_add_le (∫s in a..v,c.curvature s) (∫s in v..b,c.curvature s)
    rw [eq] at tri
    change |∫s in a..v,c.curvature s|=_ at ev
    push_cast at turn ⊢
    have full : 2*Real.pi≤|∫s in v..b,c.curvature s| := by linarith only [tri,turn,ev]
    have last:=c.local_full_turn_strip_cost uz (fun s (hs:s∈Icc v b)=>fit s ⟨hv.1.trans hs.1,hs.2⟩)
      (c.covers_circle_of_curvature_turn hv.2 uz full)
    have sum:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((c.force_continuous.pow 2).intervalIntegrable a v) ((c.force_continuous.pow 2).intervalIntegrable v b)
    simp only [Pi.pow_apply] at sum
    linarith only [early,last,sum]

theorem closed_turning_number_strip_cost {h : ℝ} {z : ℂ} (uz : ‖z‖=1)
    (fit : ∀s,|(z*c.curve s).im-h|≤1) :
    ∃j:ℤ,(∫s in 0..c.period,c.curvature s)=(j:ℝ)*(2*Real.pi) ∧
      (j.natAbs:ℝ)*((1:ℝ)/2^160)≤c.dissipation := by
  obtain ⟨j,eq⟩:=c.curvature_turns_integer
  refine ⟨j,eq,c.curvature_turn_count_strip_cost c.period_pos.le uz (fun s _=>fit s) j.natAbs ?_⟩
  rw [eq,abs_mul,abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  simp

end LengthGrowth.ClosedFrenetCurve
#print axioms LengthGrowth.ClosedFrenetCurve.local_full_turn_strip_cost
#print axioms LengthGrowth.ClosedFrenetCurve.counting_strip_turn_cost
#print axioms LengthGrowth.ClosedFrenetCurve.curvature_turn_count_strip_cost
#print axioms LengthGrowth.ClosedFrenetCurve.closed_turning_number_strip_cost
