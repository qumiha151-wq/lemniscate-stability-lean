import Migration.Density.Chord
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Solving a causal problem on a fixed interval in one contraction. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Volterra
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fence {Y Y' : ℝ → E} {B B' : ℝ → ℝ} {P : ℝ} (p : 0≤P)
    (d : ∀ x, HasDerivAt Y (Y' x) x) (e : ∀ x, HasDerivAt B (B' x) x)
    (bound : ∀ x, 0≤x → x≤P → ‖Y' x‖ ≤ B' x) :
    ‖Y P-Y 0‖ ≤ B P-B 0 := by
  have u : ∀ x, HasDerivAt (fun t => Y t-Y 0) (Y' x) x :=
    fun x => (d x).sub_const _
  have v : ∀ x, HasDerivAt (fun t => B t-B 0) (B' x) x :=
    fun x => (e x).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a:=0) (b:=P) (f:=fun t => Y t-Y 0) (B:=fun t => B t-B 0)
    (fun x _ => (u x).continuousAt.continuousWithinAt) (fun x _ => (u x).hasDerivWithinAt)
    (by simp) v (fun x hx => bound x hx.1 hx.2.le) (right_mem_Icc.mpr p)

def w (K x : ℝ) := exp (2*K*|x|)

theorem pw (K x : ℝ) : 0<w K x := exp_pos _

variable {Y G : ℝ → E} {K D : ℝ}

theorem forward (d : ∀ x, HasDerivAt Y (G x) x)
    (p : 0≤D) {t : ℝ} (pt : 0≤t) (zero : Y 0=0)
    (bound : ∀ x, |x|≤|t| → ‖G x‖≤K*(w K x*D)) :
    ‖Y t‖ ≤ w K t*(D/2) := by
  let B (x : ℝ) := exp (2*K*x)*(D/2)
  have e (x : ℝ) : HasDerivAt B (K*(exp (2*K*x)*D)) x := by
    convert (((hasDerivAt_id' x).const_mul (2*K)).exp.mul_const (D/2)) using 1 <;> try rfl
    ring
  have a := fence pt d e (fun x hx h => by
    have b := bound x (by rwa [abs_of_nonneg pt,abs_of_nonneg hx])
    rwa [w,abs_of_nonneg hx] at b)
  rw [zero,sub_zero] at a
  unfold w
  rw [abs_of_nonneg pt]
  exact a.trans (sub_le_self _ (by unfold B; positivity))

theorem exp_bound (d : ∀ x, HasDerivAt Y (G x) x)
    (p : 0≤D) {t : ℝ} (zero : Y 0=0)
    (bound : ∀ x, |x|≤|t| → ‖G x‖≤K*(w K x*D)) :
    ‖Y t‖ ≤ w K t*(D/2) := by
  rcases le_total 0 t with h|h
  · exact forward d p h zero bound
  have e (x : ℝ) : HasDerivAt (fun u => Y (-u)) (-G (-x)) x := by
    convert (d (-x)).scomp x (hasDerivAt_id' x).neg using 1 <;> try rfl
    simp
  have a := forward (K:=K) (G:=fun x => -G (-x)) e p
    (neg_nonneg.mpr h) (by simpa using zero) (fun x hx => by
      simp only [abs_neg] at hx
      simpa [w] using bound (-x) (by rwa [abs_neg]))
  simpa [w] using a

end Volterra

end

section

open MeasureTheory Real
open scoped NNReal Interval

namespace Volterra

/-- A continuous causal equation. Its value at x can use the whole
history between 0 and x. -/
structure Problem (E : Type*) [NormedAddCommGroup E] where
  L : ℝ
  K : ℝ
  F : (ℝ → E) → ℝ → E
  l : 0<L
  k : 0≤K
  cont : ∀ U, Continuous U → Continuous (F U)
  lip : ∀ {U V : ℝ → E}, Continuous U → Continuous V → ∀ {x D : ℝ},
    |x|≤L → 0≤D → (∀ y, |y|≤|x| → ‖U y-V y‖≤D) → ‖F U x-F V x‖≤K*D

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (p : Problem E)

abbrev segment := Icc (-p.L) p.L

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem ends : -p.L≤p.L := neg_le_self p.l.le

def inflate (f : C(p.segment,E)) (x : ℝ) :=
  w p.K x • f (projIcc _ _ p.ends x)

theorem cw (K : ℝ) : Continuous (w K) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id.abs)

omit [CompleteSpace E] in
theorem ci (f : C(p.segment,E)) : Continuous (p.inflate f) :=
  (cw p.K).smul (f.continuous.comp continuous_projIcc)

def primitive (a : E) (f : C(p.segment,E)) (x : ℝ) :=
  a + ∫ t in (0:ℝ)..x, p.F (p.inflate f) t

omit [CompleteSpace E] in
theorem primitive_zero (a : E) (f : C(p.segment,E)) : p.primitive a f 0 = a := by
  simp [primitive]

theorem deriv_primitive (a : E) (f : C(p.segment,E)) (x : ℝ) :
    HasDerivAt (p.primitive a f) (p.F (p.inflate f) x) x := by
  have c := p.cont _ (p.ci f)
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add a

theorem cp (a : E) (f : C(p.segment,E)) : Continuous (p.primitive a f) :=
  continuous_iff_continuousAt.mpr fun x => (p.deriv_primitive a f x).continuousAt

def step (a : E) (f : C(p.segment,E)) : C(p.segment,E) :=
  ⟨fun x => (w p.K x)⁻¹ • p.primitive a f x,
    (((cw p.K).comp continuous_subtype_val).inv₀ (fun x : p.segment => (pw p.K (x:ℝ)).ne')).smul
      ((p.cp a f).comp continuous_subtype_val)⟩

omit [CompleteSpace E] in
theorem inflate_le (f g : C(p.segment,E)) {x y : ℝ} (h : |y|≤|x|) :
    ‖p.inflate f y-p.inflate g y‖≤w p.K x*dist f g := by
  unfold inflate
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (pw _ _),←dist_eq_norm]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h
      (mul_nonneg zero_le_two p.k))) (ContinuousMap.dist_apply_le_dist _)
    dist_nonneg (pw _ _).le

end Problem
end Volterra

end

section

open MeasureTheory Real
open scoped NNReal Interval

namespace Volterra.Problem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (p : Volterra.Problem E)

theorem primitive_le (a : E) (f g : C(p.segment,E)) (x : p.segment) :
    ‖p.primitive a f x-p.primitive a g x‖ ≤ w p.K x*(dist f g/2) := by
  apply Volterra.exp_bound (Y:=fun t => p.primitive a f t-p.primitive a g t)
    (G:=fun t => p.F (p.inflate f) t-p.F (p.inflate g) t)
    (fun t => (p.deriv_primitive a f t).sub (p.deriv_primitive a g t)) dist_nonneg
  · simp [p.primitive_zero]
  intro t ht
  exact p.lip (p.ci f) (p.ci g) (ht.trans (abs_le.mpr x.property))
    (mul_nonneg (Volterra.pw _ _).le dist_nonneg) (fun _ h => p.inflate_le f g h)

theorem contraction (a : E) : ContractingWith (1/2 : ℝ≥0) (p.step a) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  change dist ((w p.K x)⁻¹ • p.primitive a f x)
    ((w p.K x)⁻¹ • p.primitive a g x) ≤ _
  have h := pw p.K x
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    inv_mul_le_iff₀ h]
  push_cast
  exact (p.primitive_le a f g x).trans (le_of_eq (by ring))

theorem exists_solution (a : E) :
    ∃ U : ℝ → E, Continuous U ∧ U 0 = a ∧
      ∀ x, |x|≤p.L → HasDerivAt U (p.F U x) x := by
  have h := p.contraction a
  let f := ContractingWith.fixedPoint (p.step a) h
  have e : p.step a f=f := h.fixedPoint_isFixedPt
  have eq (x : ℝ) (hx : |x|≤p.L) : p.inflate f x=p.primitive a f x := by
    let t : p.segment := ⟨x,abs_le.mp hx⟩
    have u := DFunLike.congr_fun e t
    change (w p.K x)⁻¹ • p.primitive a f x=f t at u
    unfold inflate
    rw [projIcc_of_mem p.ends (abs_le.mp hx),←u,smul_inv_smul₀ (pw p.K x).ne']
  refine ⟨_,p.cp a f,p.primitive_zero a f,?_⟩
  intro x hx
  have r := p.lip (p.ci f) (p.cp a f) hx (D:=0) le_rfl
    (fun y hy => by rw [eq y (hy.trans hx),sub_self,norm_zero])
  rw [mul_zero] at r
  have re := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm r (norm_nonneg _)))
  rw [←re]
  exact p.deriv_primitive a f x

end Volterra.Problem

end

end MigrationGeometry.Density
