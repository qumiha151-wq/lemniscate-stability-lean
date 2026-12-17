import LengthGrowth.Scale.Recovery

/-! Controlling the first spatial derivatives on a low energy interval. -/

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

variable [CompleteSpace V]

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

omit h [CompleteSpace V] in
theorem root_small : √(p.read x).A ≤ 1 :=
  sqrt_le_iff.mpr ⟨zero_le_one,a.trans (by norm_num [quiet])⟩

omit h [CompleteSpace V] in
theorem A_root : |(p.read x).A| ≤ √(p.read x).A := by
  rw [abs_of_nonneg (p.A_nn x)]
  nlinarith only [sq_sqrt (p.A_nn x),root_small a,sqrt_nonneg (p.read x).A]

omit h [CompleteSpace V] in
theorem A_cap : |(p.read x).A| ≤ 1 := (A_root a).trans (root_small a)

omit [CompleteSpace V] in
theorem U_cap : ‖(p.read x).U‖ ≤ 512 :=
  (h.angular_avg mild0 x).trans (by linarith only [root_small a])

omit [CompleteSpace V] in
theorem C_cap : ‖(p.read x).C‖ ≤ 512 :=
  (h.angular_avg mild1 x).trans (by linarith only [root_small a])

omit [CompleteSpace V] in
theorem Cs_cap : ‖(p.slope x).C‖ ≤ 512 :=
  (h.angular_avg mild2 x).trans (by linarith only [root_small a])

theorem Bs_cap : ‖(p.slope x).B‖ ≤ 256 := by
  rw [h.tan_slope]
  exact (h.curvature_avg mild0 x).trans (by linarith only [root_small a])

omit [CompleteSpace V] in
theorem Z_sqrt : ‖(p.read x).Z‖ ≤ 4096*√(p.read x).A :=
  ((p.read x).Z_bound (h.Bcap x) (A_root a) (h.angular_avg mild1 x)).trans
    (by linarith only [sqrt_nonneg (p.read x).A])

omit [CompleteSpace V] in
theorem Z_cap : ‖(p.read x).Z‖ ≤ 4096 :=
  (h.Z_sqrt a).trans (by linarith only [root_small a])

theorem Z_floor : (p.read x).A ≤ ‖(p.read x).Z‖ := by
  have e := dot_bound (le_refl ‖(p.read x).Z‖) (h.Bcap x)
  rw [(p.read x).dot (h.Bfloor a) (h.antiC x),mul_one,abs_of_nonneg (p.A_nn x)] at e
  exact e

omit [CompleteSpace V] in
theorem defect_cap : ‖(p.read x).defect‖ ≤ 10000 :=
  (dif_bound (h.C_cap a) (biv_bound (h.Z_cap a) (h.Bcap x))).trans (by norm_num)

theorem W_cap {u : ℝ} (hu : u ∈ band) : ‖p.W (x-u)‖ ≤ 8192*p.amp x^2 := by
  rw [p.amp_sq]
  linarith only [norm_le_norm_sub_add (p.W (x-u)) (p.read x).Z,h.near a u hu,h.Z_cap a,
    p.noise_nn x]

theorem K_cap {u : ℝ} (hu : u ∈ band) : ‖p.K (x-u)‖ ≤ 128*p.amp x := by
  have k := (h.W_floor (x-u)).trans (h.W_cap a hu)
  unfold Arc.e at k
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (p.amp_nn x))
  nlinarith only [k]

theorem K_center : ‖p.K x‖ ≤ 128*p.amp x := by
  simpa using h.K_cap a (u:=0) (by constructor <;> norm_num)

theorem As_cap {w : ℝ → ℝ} (hw : Mild w) :
    |avg w p.e x| ≤ 16384*p.amp x := by
  have amp := p.amp_nn x
  have k := (p.weight_L x).trans (by linarith only [root_small a] :
    2*√(p.read x).A ≤ 2)
  rw [← Real.norm_eq_abs]
  apply (avg_l2 (h.cweighted x) (c:=4096*p.amp x) _ (by positivity)).trans
  · linarith only [mul_le_mul_of_nonneg_left k amp]
  · intro u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (p.en _)]
    calc
      _ = |w u| * (‖p.K (x-u)‖ * ‖p.K (x-u)‖ /2) := by rw [Arc.e,sq]
      _ ≤ 64*√(ρ u)*(128*p.amp x * ‖p.K (x-u)‖/2) := by
        gcongr
        · exact hw u hu
        · exact h.K_cap a hu
      _ = _ := by ring

end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

omit [CompleteSpace V] in
theorem cforce (x : ℝ) : Continuous (fun u => ‖p.F (x-u)‖) :=
  (h.cF.comp (continuous_const.sub continuous_id)).norm

omit [CompleteSpace V] in
theorem ess (x : ℝ) : HasDerivAt p.es
    (‖p.Ks x‖^2 + p.speed x - 6*p.e x^2) x := by
  rw [show p.es = fun s => ⟪p.W s,p.K s⟫ from funext h.es_W]
  apply ((h.Ws x).inner ℝ (h.Ks x)).congr_deriv
  have e : ⟪p.W x,p.Ks x⟫ = ‖p.Ks x‖^2 - 6*p.e x^2 := by
    have d := real_inner_self_eq_norm_sq (p.Ks x)
    conv_lhs at d => lhs; rw [Arc.Ks]
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm (p.Ks x) (p.T x),h.Ks_dot] at d
    linarith only [d]
  rw [e,real_inner_comm (p.K x) (p.F x),Arc.speed]
  ring

omit [CompleteSpace V] in
theorem ks_avg (x : ℝ) :
    avg ρ (fun s => ‖p.Ks s‖^2) x + avg ρ p.speed x -
    6*avg ρ (fun s => p.e s^2) x = avg ρ₂ p.e x := by
  have c : Continuous (fun s => ‖p.Ks s‖^2) := h.cKs.norm.pow 2
  have b : Continuous (fun s => p.e s^2) := h.ce.pow 2
  have w := kρ.parts h.ces (g:=fun s => ‖p.Ks s‖^2+p.speed s-6*p.e s^2)
    ((c.add h.cSpeed).sub (b.const_mul _)) h.ess x
  rw [avg_sub (f:=fun y => ‖p.Ks y‖^2+p.speed y) cρ (c.add h.cSpeed) (b.const_mul 6), avg_add cρ c h.cSpeed,
    kρ₁.parts h.ce h.ces h.es] at w
  have k := avg_smul (6:ℝ) ρ (fun s => p.e s^2) x
  simp only [smul_eq_mul] at k
  rwa [k] at w

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

omit [CompleteSpace V] in
theorem speed_avg {w : ℝ → ℝ} (hw : Mild w) :
    |avg w p.speed x| ≤ 128*p.noise x := by
  rw [← Real.norm_eq_abs]
  apply (avg_cs (h.cweighted x) (h.cforce x) _ (c:=64) (by norm_num)).trans
  · rw [← p.noise_eq]
    have k := (p.weight_L x).trans (by linarith only [root_small a] :
      2*√(p.read x).A ≤ 2)
    linarith only [mul_le_mul_of_nonneg_right k (p.noise_nn x)]
  · intro u hu
    rw [Real.norm_eq_abs]
    exact (mul_le_mul (hw u hu) (abs_real_inner_le_norm ..) (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))

theorem e2_avg : avg ρ (fun s => p.e s^2) x ≤ 8192*p.amp x^2 := by
  have k := (le_abs_self _).trans (A_cap a)
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 8192*p.amp x^2) k)
  change _ ≤ _ * avg ρ p.e x
  simp only [avg,smul_eq_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (cρ.mul ((h.ce.comp (continuous_const.sub continuous_id)).pow 2)).intervalIntegrable ..
  · exact ((cρ.mul (h.ce.comp (continuous_const.sub continuous_id))).const_mul _).intervalIntegrable ..
  intro u hu
  have i := (h.W_floor (x-u)).trans (h.W_cap a hu)
  rw [sq,mul_left_comm (8192*p.amp x^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i (p.en _)) (ρpos _)

theorem ks_weight :
    √(∫ u in (-1:ℝ)..1, (√(ρ u)*‖p.Ks (x-u)‖)^2) ≤ 300*p.amp x := by
  have eq : (∫ u in (-1:ℝ)..1, (√(ρ u)*‖p.Ks (x-u)‖)^2) =
      avg ρ (fun s => ‖p.Ks s‖^2) x := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only [mul_pow,sq_sqrt (ρpos u),smul_eq_mul]
  rw [eq]
  have h1 := p.amp_one x
  apply sqrt_le_iff.mpr
  constructor
  · linarith
  · have y := h.speed_avg a mild0
    have z := h.As_cap a mild2
    linarith only [h.ks_avg x,h.e2_avg a, (abs_le.mp y).1,(abs_le.mp z).2,p.amp_sq x,
      mul_le_mul_of_nonneg_left h1 (p.amp_nn x),p.noise_nn x]

end Curve

end

end LengthGrowth.Scale
