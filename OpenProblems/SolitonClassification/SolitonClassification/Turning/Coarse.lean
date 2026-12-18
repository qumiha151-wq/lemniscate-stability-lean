import SolitonClassification.Turning.Force

/-! # A preliminary uniform error estimate -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem coarse_numeric (cap : raw k ≤ 0.477) (s : ℝ) :
    k s^2 ≤ 0.61+0.048*raw a := by
  have h := pow_le_pow_left₀ (un k) cap 2
  have i : rms k^2 ≤ 0.04 := by
    linarith only [h,rscale k,mul_le_mul_of_nonneg_right tl (sq_nonneg (rms k)),sq_nonneg (rms k)]
  linarith only [i,z.coarse s,z.by_parts,h,sq_nonneg (raw v-5*raw k),
    mul_le_mul_of_nonneg_right cap (un a),un a]

end Jet

theorem product_error {x y M : ℝ} (h : |y| ≤ 2.686) (j : |x-y| ≤ M) :
    |(x^3-y^3)/2-0.72*(x-y)| ≤
      (10.11+4.03*M+0.5*M^2)*|x-y| := by
  have o := (abs_nonneg _).trans j
  have p : |1.5*y^2-0.72| ≤ 10.11 := by
    rw [abs_le]
    have v := pow_le_pow_left₀ (abs_nonneg y) h 2
    rw [sq_abs] at v
    constructor <;> linarith [sq_nonneg y]
  have r : |1.5*y*(x-y)| ≤ 4.03*M := by
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 1.5 by norm_num)]
    exact mul_le_mul (by linarith) j (abs_nonneg _) (by norm_num)
  have q : |0.5*(x-y)^2| ≤ 0.5*M^2 := by
    have i := pow_le_pow_left₀ (abs_nonneg _) j 2
    rw [sq_abs] at i
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left i (by norm_num)
  rw [show (x^3-y^3)/2-0.72*(x-y)=
    (1.5*y^2-0.72+1.5*y*(x-y)+0.5*(x-y)^2)*(x-y) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add p r)) q)) (abs_nonneg _)

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- A bound on the residual is sufficient. Neither the shape equation
nor the sign pattern of the test function is needed here. -/
structure Near (k v a : ℝ → ℝ) : Prop extends Jet k v a where
  fit : raw (fun t => k t-wave t) ≤ 0.477
  stress : raw (residual k a) ≤ 3.06

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem jet : Jet (fun t => k t-wave t) (fun t => v t-slope t) (fun t => a t-accel t) :=
  z.toJet.sub wave_jet

theorem accel_bound {M : ℝ} (m : ∀ t, |k t-wave t| ≤ M) :
    raw (fun t => a t-accel t) ≤ 6.06+0.477*(10.11+4.03*M+0.5*M^2) := by
  let e (t : ℝ) := (k t^3-wave t^3)/2-0.72*(k t-wave t)
  have ck := z.ck
  have ce : Continuous e := by unfold e;fun_prop
  have n := (abs_nonneg _).trans (m 0)
  have y : 0 ≤ 10.11+4.03*M+0.5*M^2 := by positivity
  have j := u_mul z.jet.ck ce y (fun t => product_error (wave_bound t) (m t))
  have l := mul_le_mul_of_nonneg_left z.fit y
  have c : Continuous (residual k a) := residual_c z.ck z.ca
  have r := u_tri c (residual_c wave_c accel_c)
  have p := u_tri (c.fun_sub (residual_c wave_c accel_c)) ce
  have g : (fun t => residual k a t-residual wave accel t-e t) = (fun t => a t-accel t) := by
    funext t; unfold residual force e; ring
  rw [g] at p
  linarith only [p,r,l,j,z.stress,wave_raw]

theorem preliminary (t : ℝ) : |k t-wave t| ≤ 1.3 := by
  obtain ⟨s,m⟩ := periodic_max z.jet.pk z.jet.ck
  apply (m t).trans
  have p := z.accel_bound m
  have i := z.jet.coarse_numeric z.fit s
  rw [sq_abs] at p
  by_contra! h
  have j := sq_nonneg (|k s-wave s|-1.3)
  rw [sub_sq,sq_abs] at j
  linarith only [p,i,j,h]
end Near

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Jet.coarse_numeric
#print axioms ClosedSimilarity.Turning.product_error
#print axioms ClosedSimilarity.Turning.Near.accel_bound
#print axioms ClosedSimilarity.Turning.Near.preliminary
