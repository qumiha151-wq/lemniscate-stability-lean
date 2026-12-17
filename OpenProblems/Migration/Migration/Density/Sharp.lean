import Migration.Density.Inverse

/-! An explicit continuous source forcing the logarithmic loss. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

namespace Sharp

variable {d : ℝ}

def datum (d x : ℝ) := ((1/(|sin x|+d):ℝ):ℂ)

def test (p : 0<d) (s : d≤1/2) : Chart where
  d:=d
  om:=1/2
  G:=datum d
  J:=fun _ => 0
  P:=fun _ => 0
  positive:=p
  thin:=s
  shift:=by norm_num
  cg:=Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_sin.abs.add continuous_const)
      (fun x => (show 0 < |sin x|+d by positivity).ne'))
  cj:=continuous_const
  cp:=continuous_const

theorem symmetry (p : 0<d) (s : d≤1/2) : (test p s).Symmetric := by
  constructor <;> constructor <;> intro x <;>
    simp only [test,datum,Real.sin_periodic x,Real.sin_pi_sub,one_mul,mul_zero]

theorem normalized (p : 0<d) (s : d≤1/2) : (test p s).Size 1 1 := by
  refine ⟨zero_lt_one,by norm_num [test],zero_le_one,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · simp only [test,datum,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
      (by positivity : 0<1/(|sin x|+d)),one_mul]
    exact le_add_of_nonneg_left zero_le_one
  · simp only [test,norm_zero]
    positivity
  · simp only [test,norm_zero]
    positivity

variable {u : Phase} {H : ℝ}

theorem parts (a : ∀ x, u.size 1 x ≤ H) (x : ℝ) :
    ‖u.y x‖≤H ∧ ‖u.z x‖≤H ∧
    u.radius x^2*‖u.r x‖≤H*(1+u.radius x) := by
  have b := (u.size_ge zero_lt_one x).trans (a x)
  rw [u.rad_eq,one_mul,one_mul] at b
  have p := u.radius_pos x
  have l : 0≤‖u.I x‖/(1+u.radius x) := by positivity
  have m : 0≤u.radius x*‖u.b x‖ := by positivity
  have n : 0≤u.radius x^2*‖u.r x‖/(1+u.radius x) := by positivity
  refine ⟨?_,?_,(div_le_iff₀ (by positivity : 0<1+u.radius x)).mp ?_⟩
  all_goals linarith [norm_nonneg (u.y x),norm_nonneg (u.z x)]

theorem spike (a : ∀ x, u.size 1 x ≤ H) (x : ℝ) :
    ‖2*u.d*u.r x‖ ≤ 2*H*(4+Peaks.Bd u.d x) := by
  obtain ⟨b,_,e⟩ := parts a x
  have hh := (norm_nonneg _).trans b
  have p := u.radius_pos x
  have d0 := u.pos
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d0]
  have s : u.d*‖u.r x‖ ≤ H*(1+u.d/u.radius x^2) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    rw [mul_assoc H,add_mul,div_mul_cancel₀ _ (sq_pos_of_pos p).ne']
    linarith [mul_le_mul_of_nonneg_left e d0.le,
      mul_le_mul_of_nonneg_right (u.radius_term x) (show 0≤H*u.radius x by positivity)]
  have t : u.d/u.radius x^2 ≤ 3+Peaks.Bd u.d x := Peaks.pay_B u.pos u.small x
  linarith [mul_le_mul_of_nonneg_left t hh]

end Sharp

end

section

open Real
namespace Sharp

def v (u : Phase) (H x : ℝ) := (u.z x).re-log (x+u.d)+2*H*(5*x+Peaks.B u.d x)
def dv (u : Phase) (H x : ℝ) := (2*u.d*u.r x+u.G x-(u.om+1)*u.y x).re -
    1/(x+u.d)+2*H*(5+Peaks.Bd u.d x)

variable {u : Phase} {H : ℝ}

theorem derivative (u : Phase) (H x : ℝ) (h : 0≤x) :
    HasDerivAt (v u H) (dv u H x) x := by
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (u.dz x)
  have b := ((hasDerivAt_id' x).add_const u.d).log (add_pos_of_nonneg_of_pos h u.pos).ne'
  have c := (((hasDerivAt_id' x).const_mul 5).add (Peaks.dB u.pos x)).const_mul (2*H)
  convert (a.sub b).add c using 1 <;> try rfl
  rw [mul_one]
  rfl

theorem positive (a : ∀ x, u.size 1 x≤H) (f : u.G=datum u.d)
    (z : u.om=1/2) (x : ℝ) (h : 0≤x) : 0≤dv u H x := by
  have p := u.pos
  have q : |sin x| ≤ x := (Real.abs_sin_le_abs (x:=x)).trans (abs_of_nonneg h).le
  have l : 1/(x+u.d) ≤ (u.G x).re := by
    rw [f,datum,Complex.ofReal_re]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left q _)
  have m : ((u.om+1)*u.y x).re≤2*H := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,z]
    exact mul_le_mul (by norm_num : ‖(1:ℂ)/2+1‖≤2) (parts a x).1 (norm_nonneg _) zero_le_two
  have b := (neg_le_abs (2*u.d*u.r x:ℂ).re).trans
    ((Complex.abs_re_le_norm _).trans (spike a x))
  unfold dv
  rw [Complex.sub_re,Complex.add_re]
  linarith

theorem lower (a : ∀ x, u.size 1 x≤H) (f : u.G=datum u.d) (z : u.om=1/2) :
    log (1/u.d) < 16*H := by
  obtain ⟨x,k,e⟩ := exists_hasDerivAt_eq_slope (v u H) (dv u H)
    zero_lt_one (fun t h => (derivative u H t h.1).continuousAt.continuousWithinAt)
    (fun t h => derivative u H t h.1.le)
  have b := positive a f z x k.1.le
  rw [e,sub_zero,div_one] at b
  have p0 := (Complex.abs_re_le_norm _).trans (parts a 0).2.1
  have p1 := (Complex.abs_re_le_norm _).trans (parts a 1).2.1
  have l := Real.log_pos (lt_add_of_pos_right 1 u.pos)
  have r := mul_le_mul_of_nonneg_left (abs_le.mp (Peaks.size_B u.d 1)).2
    ((abs_nonneg _).trans p0)
  have e0 : Peaks.B u.d 0=0 := by simp [Peaks.B]
  unfold v at b
  rw [e0,zero_add] at b
  rw [one_div,Real.log_inv]
  linarith [(abs_le.mp p0).1,(abs_le.mp p1).2]

end Sharp

end

section

open Real
namespace Sharp

/-- The logarithmic loss in the complete estimate cannot be removed.
There is a single explicit family with data norm one and frequency zero. -/
theorem optimal {d : ℝ} (p : 0<d) (s : d≤1/200000000) :
    ∃ w : Chart, w.d=d ∧ w.om=1/2 ∧ w.Symmetric ∧ w.Size 1 1 ∧
      w.G=datum d ∧ (∀ x, w.J x=0) ∧ (∀ x, w.P x=0) ∧
      (∃! u : Phase, w.Solves u) ∧
      ∀ u : Phase, w.Solves u → ∃ x, log (1/d)<16*u.size 1 x := by
  have e : d≤1/2 := by linarith
  refine ⟨test p e,rfl,rfl,symmetry p e,normalized p e,rfl,fun _ => rfl,fun _ => rfl,
    (test p e).unique (symmetry p e) s,?_⟩
  intro u a
  obtain ⟨b,c,g,_⟩ := a
  change u.d=d at b
  change u.om=1/2 at c
  change u.G=datum d at g
  by_contra! h
  have bound (x : ℝ) : u.size 1 x≤log (1/d)/16 := by linarith [h x]
  have r := lower bound (by rwa [b]) c
  rw [b] at r
  linarith
end Sharp

end

end MigrationGeometry.Density
