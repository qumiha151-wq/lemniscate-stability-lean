import LengthGrowth.Scale.Oscillation

/-! The four observations and nondegeneracy of the mean tangent. -/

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

def quiet : ℝ := 1/256
theorem quiet_pos : 0 < quiet := by norm_num [quiet]
theorem quiet_small : 16*quiet ≤ 1 := by norm_num [quiet]

/-- Data observed by a unit window. The entries are energy, tangent,
angular moment and its space derivative. -/
structure Data (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  A : ℝ
  B : V
  U : Op V
  C : Op V

namespace Arc
variable (p : Arc V)

def read (x : ℝ) : Data V :=
  ⟨avg ρ p.e x,avg ρ p.T x,avg ρ p.R x,avg ρ₁ p.R x⟩
def slope (x : ℝ) : Data V :=
  ⟨avg ρ₁ p.e x,avg ρ₁ p.T x,avg ρ₁ p.R x,avg ρ₂ p.R x⟩
def noise (x : ℝ) := √(vol p.d 1 x)
def amp (x : ℝ) := √(1+p.noise x)
def loss (x : ℝ) := avg ρ p.d x
def P₀ (x : ℝ) := avg ρ (fun y => p.flux y + p.v y*p.e y) x
def Q₀ (x : ℝ) := avg ρ p.Xv x
def P (x : ℝ) := p.P₀ x - p.v x*(p.read x).A
def Q (x : ℝ) := p.Q₀ x - p.v x • (p.read x).B

theorem read_A (x : ℝ) : (p.read x).A = load p.e 1 x := (load_one ..).symm
theorem A_nn (x : ℝ) : 0 ≤ (p.read x).A := by rw [p.read_A]; exact load_nonneg p.en 1 x
omit [InnerProductSpace ℝ V] in
theorem noise_nn (x : ℝ) : 0 ≤ p.noise x := sqrt_nonneg _
omit [InnerProductSpace ℝ V] in
theorem vol_nn (x : ℝ) : 0 ≤ vol p.d 1 x :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => p.dn _)
omit [InnerProductSpace ℝ V] in
theorem noise_sq (x : ℝ) : p.noise x^2 = vol p.d 1 x := sq_sqrt (p.vol_nn x)
omit [InnerProductSpace ℝ V] in
theorem amp_sq (x : ℝ) : p.amp x^2 = 1+p.noise x :=
  sq_sqrt (add_nonneg zero_le_one (p.noise_nn x))
omit [InnerProductSpace ℝ V] in
theorem amp_one (x : ℝ) : 1 ≤ p.amp x := le_sqrt_of_sq_le (by linarith only [p.noise_nn x])
omit [InnerProductSpace ℝ V] in
theorem amp_nn (x : ℝ) : 0 ≤ p.amp x := zero_le_one.trans (p.amp_one x)
omit [InnerProductSpace ℝ V] in
theorem noise_eq (x : ℝ) : p.noise x = √(∫ u in (-1:ℝ)..1, ‖p.F (x-u)‖^2) := by
  rw [noise,vol_one]; rfl

end Arc

namespace Motion
variable (m : Motion V)

def rate (t x : ℝ) : Data V :=
  ⟨avg ρ (m.en t) x,avg ρ (m.Tt t) x,avg ρ (m.Rt t) x,avg ρ₁ (m.Rt t) x⟩
def mixed (t x : ℝ) : Data V :=
  ⟨avg ρ₁ (m.en t) x,avg ρ₁ (m.Tt t) x,avg ρ₁ (m.Rt t) x,avg ρ₂ (m.Rt t) x⟩

end Motion

namespace Data
variable (q : Data V)
def transport (s : Data V) (v : ℝ) : Data V :=
  ⟨q.A - v*s.A, q.B - v • s.B, q.U - v • s.U, q.C - v • s.C⟩
def n := max (1/4) (‖q.B‖^2)
def Z := q.n⁻¹ • (q.A • q.B + q.C q.B)
def lin (s : Data V) :=
  s.A • q.B + q.A • s.B + s.C q.B + q.C s.B - (2*⟪q.B,s.B⟫) • q.Z
def dz (s : Data V) := q.n⁻¹ • q.lin s
def rem (s : Data V) := q.dz s - (q.n⁻¹*s.A) • q.B
def defect := q.C - biv q.Z q.B

theorem n_pos : 0 < q.n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_max_left ..)
theorem n_inv : q.n⁻¹ ≤ 4 := by
  rw [inv_le_comm₀ q.n_pos (by norm_num)]
  exact le_trans (by norm_num : (4:ℝ)⁻¹ ≤ 1/4) (le_max_left ..)
theorem n_eq (h : 1/2 < ‖q.B‖) : q.n = ‖q.B‖^2 := max_eq_right (by nlinarith)
theorem dot (h : 1/2 < ‖q.B‖) (k : Anti q.C) : ⟪q.Z,q.B⟫ = q.A := by
  rw [Z, real_inner_smul_left,stress_perp _ _ _ k,← q.n_eq h]
  field_simp [q.n_pos.ne']
theorem dz_trans (r s : Data V) (v : ℝ) :
    q.dz (r.transport s v) = q.dz r - v • q.dz s := by
  simp only [dz,lin,transport,sub_apply,smul_apply,map_sub,map_smul,inner_sub_right,
    real_inner_smul_right]
  module

end Data
def Motion.mat (m : Motion V) (t x : ℝ) :=
  (m.rate t x).transport ((m.p t).slope x) ((m.p t).v x)

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

def Mild (w : ℝ → ℝ) := ∀ u ∈ band, |w u| ≤ 64*√(ρ u)
def BoundedWeight (w : ℝ → ℝ) := ∀ u ∈ band, |w u| ≤ 300

theorem cap_root {u : ℝ} (hu : u ∈ band) : √(ρ u) ≤ 2 :=
  sqrt_le_iff.mpr ⟨by norm_num,by linarith only [ρcap hu]⟩

theorem mild_of_square {w : ℝ → ℝ} (h : ∀ u ∈ band, w u^2 ≤ 4096*ρ u) : Mild w := by
  intro u hu
  have pos := sqrt_nonneg (ρ u)
  have eq := sq_sqrt (ρpos u)
  nlinarith only [h u hu,eq,sq_abs (w u),pos,abs_nonneg (w u)]

theorem Mild.cap {w : ℝ → ℝ} (h : Mild w) : BoundedWeight w :=
  fun _ hu => (h _ hu).trans (by linarith only [cap_root hu])

theorem mild0 : Mild ρ := mild_of_square fun u hu => by nlinarith only [ρcap hu,ρpos u]
theorem mild1 : Mild ρ₁ := mild_of_square fun u hu => by
  linarith only [(weight_derivs hu).1,ρpos u]
theorem mild2 : Mild ρ₂ := mild_of_square fun u hu => by
  linarith only [(weight_derivs hu).2.1,ρpos u]
theorem cap3 : BoundedWeight ρ₃ := fun _ h => (weight_derivs h).2.2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Arc
variable (p : Arc V)

omit [InnerProductSpace ℝ V] in
theorem weight_sq (x : ℝ) :
    (∫ u in (-1:ℝ)..1, (√(ρ u)*‖p.K (x-u)‖)^2) = 2*avg ρ p.e x := by
  unfold avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [mul_pow,sq_sqrt (ρpos u),e]
  ring

theorem weight_L (x : ℝ) :
    √(∫ u in (-1:ℝ)..1, (√(ρ u)*‖p.K (x-u)‖)^2) ≤ 2*√(p.read x).A := by
  rw [p.weight_sq]
  change √(2*(p.read x).A) ≤ _
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  gcongr
  norm_num

end Arc

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem cweighted (x : ℝ) : Continuous (fun u => √(ρ u)*‖p.K (x-u)‖) :=
  cρ.sqrt.mul ((h.cK.comp (continuous_const.sub continuous_id)).norm)

theorem curvature_avg {w : ℝ → ℝ} (hw : Mild w) (x : ℝ) :
    ‖avg w p.K x‖ ≤ 256*√(p.read x).A := by
  apply (avg_l2 (h.cweighted x) (c:=64) _ (by norm_num)).trans
  · linarith only [p.weight_L x]
  · intro u hu
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw u hu) (norm_nonneg _)

theorem angular_avg {w : ℝ → ℝ} (hw : Mild w) (x : ℝ) :
    ‖avg w p.R x‖ ≤ 512*√(p.read x).A := by
  apply (avg_l2 (h.cweighted x) (c:=128) _ (by norm_num)).trans
  · linarith only [p.weight_L x]
  · intro u hu
    calc
      _ ≤ 64*√(ρ u)*(2*‖p.K (x-u)‖*‖p.T (x-u)‖) :=
        mul_le_mul (hw u hu) (biv_norm _ _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [h.unit]; ring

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
theorem Bcap (x : ℝ) : ‖(p.read x).B‖ ≤ 1 :=
  avg_prob (f:=p.T) (x:=x) (fun _ _ => (h.unit _).le)

theorem W_osc (x : ℝ) {u : ℝ} (hu : u ∈ band) :
    ‖p.W (x-u)-p.W x‖ ≤ p.noise x := by
  rw [Arc.noise_eq]
  apply le_sqrt_of_sq_le
  have j := local_osc h.cF h.Ws (x:=x) hu zero_le_one
    (h:=(fun z => ‖p.F (x-z)‖^2))
    (((h.cF.comp (continuous_const.sub continuous_id)).norm).pow 2)
    (fun z => sq_nonneg _) (fun z _ => by rw [one_mul])
  rwa [one_mul] at j

theorem T_osc (x : ℝ) {u : ℝ} (hu : u ∈ band) :
    |ρ u| * ‖p.T (x-u)-p.T x‖ ≤ 2*√(p.read x).A := by
  have j := local_osc h.cK h.Ts (x:=x) hu (ρpos u) ((h.cweighted x).pow 2)
    (fun _ => sq_nonneg _) (fun z hz => by
      simp only [Pi.pow_apply,mul_pow,sq_sqrt (ρpos z)]
      exact mul_le_mul_of_nonneg_right (ρ_mono hu hz) (sq_nonneg _))
  simp only [Pi.pow_apply,p.weight_sq] at j
  rw [abs_of_nonneg (ρpos u)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (p.A_nn x)]
  change ρ u * ‖p.T (x-u)-p.T x‖^2 ≤ 2*(p.read x).A at j
  have a := mul_le_mul_of_nonneg_left j (ρpos u)
  have b := mul_le_mul_of_nonneg_right (ρcap hu) (p.A_nn x)
  linarith only [a,b]

theorem Bclose (x : ℝ) : ‖(p.read x).B-p.T x‖ ≤ 4*√(p.read x).A := by
  have z := avg_sup (x:=x) (f:=fun y => p.T y-p.T x) (w:=ρ) (fun _ hu => h.T_osc x hu)
  rw [avg_sub cρ h.cT continuous_const,avg_const] at z
  refine z.trans ?_
  exact le_of_eq (by ring)

theorem antiU (x : ℝ) : Anti (p.read x).U :=
  avg_anti cρ h.cR (fun _ => biv_anti _ _) x
theorem antiC (x : ℝ) : Anti (p.read x).C :=
  avg_anti cρ₁ h.cR (fun _ => biv_anti _ _) x

theorem tan_slope (x : ℝ) : (p.slope x).B = avg ρ p.K x :=
  (kρ.parts h.cT h.cK h.Ts x).symm

theorem angle_s (x : ℝ) : (p.read x).C = avg ρ p.torque x :=
  (kρ.parts h.cR h.cτ h.R_s x).symm
theorem angle_ss (x : ℝ) : (p.slope x).C = avg ρ₁ p.torque x :=
  (kρ₁.parts h.cR h.cτ h.R_s x).symm

theorem Bfloor {x : ℝ} (a : (p.read x).A ≤ quiet) : 1/2 < ‖(p.read x).B‖ := by
  have q : √(p.read x).A ≤ 1/16 :=
    sqrt_le_iff.mpr ⟨by norm_num,a.trans (by norm_num [quiet])⟩
  have d := norm_sub_norm_le (p.T x) (p.read x).B
  rw [h.unit,norm_sub_rev] at d
  linarith only [q,d,h.Bclose x]

end Curve

end

end LengthGrowth.Scale
