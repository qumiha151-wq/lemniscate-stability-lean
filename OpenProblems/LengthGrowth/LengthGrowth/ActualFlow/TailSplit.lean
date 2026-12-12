import LengthGrowth.ActualFlow.TailWave

noncomputable section
namespace LengthGrowth.RotatingFront.Tail

namespace Block
variable (d : Block)

def det := (d.v-d.r)^2+8*d.a^2*(d.v+d.r)
def delta := pair ((d.v-d.r) • at2 0 + (4*d.a) • at2 1)
    ((-2*d.a*(d.v+d.r)) • at2 0 + (d.v-d.r) • at2 1)
def deltaInv := d.det⁻¹ • pair ((d.v-d.r) • at2 0 - (4*d.a) • at2 1)
    ((2*d.a*(d.v+d.r)) • at2 0 + (d.v-d.r) • at2 1)
def residual := boundary d.w d.a d.v
def uProj := d.deltaInv.comp d.residual
def sProj := top-d.uProj

theorem det_ge (ha : 1/4 ≤ d.a) : 1 ≤ d.det := by
  have h : (1:ℝ)/16 ≤ d.a^2 := by nlinarith
  have k : 2 ≤ d.v+d.r := by linarith only [d.lo,d.lo']
  have j := mul_le_mul h k (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _)
  unfold det
  linarith only [j,sq_nonneg (d.v-d.r)]

theorem cross (x : V2) : d.residual (d.opposite.incl x) = d.delta x := by
  apply eq2 <;> simp [residual,boundary,opposite,incl,includePlane,sheet,delta] <;> ring

theorem cancel (ha : 1/4 ≤ d.a) (x : V2) : d.deltaInv (d.delta x) = x := by
  have h : d.det ≠ 0 := ne_of_gt (by linarith only [d.det_ge ha])
  apply eq2 <;> simp [deltaInv,delta] <;> field_simp <;> unfold det <;> ring

theorem cancel' (ha : 1/4 ≤ d.a) (x : V2) : d.delta (d.deltaInv x) = x := by
  have h : d.det ≠ 0 := ne_of_gt (by linarith only [d.det_ge ha])
  apply eq2 <;> simp [deltaInv,delta] <;> field_simp <;> unfold det <;> ring

theorem inverse_bound (ha : 1/4 ≤ d.a) (x : V2) : ‖d.deltaInv x‖ ≤ 4*‖x‖ := by
  have hp : 0 < d.det := by linarith only [d.det_ge ha]
  have hv : |d.v-d.r| ≤ 1 := abs_le.mpr
    ⟨by linarith only [d.lo,d.hi'],by linarith only [d.hi,d.lo']⟩
  have hc := abs_le.mp d.sa
  have h4 : |-(4*d.a)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : |2*d.a*(d.v+d.r)| ≤ 3 := by
    have u : 0 ≤ d.v+d.r := by linarith only [d.lo,d.lo']
    have p : 2*d.a ≤ 2/3 := by linarith
    have r : d.v+d.r ≤ 16/5 := by linarith only [d.hi,d.hi']
    rw [abs_of_nonneg (mul_nonneg (by linarith) u)]
    exact (mul_le_mul p r u (by norm_num)).trans (by norm_num)
  unfold deltaInv
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (d.det_ge ha))).trans
  apply le2 <;> simp only [pair_fst,pair_snd,add_apply,sub_apply,smul_apply,smul_eq_mul,at2_app]
  · rw [sub_eq_add_neg,← neg_mul]
    exact (row_bound hv h4 (coord2 x 0) (coord2 x 1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · exact (row_bound hm hv (coord2 x 0) (coord2 x 1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem u_bound (ha : 1/4 ≤ d.a) (x : V4) : ‖d.uProj x‖ ≤ 16*‖x‖ := by
  have h : ‖d.residual‖ ≤ 4 := boundary_bound d.sw d.sa (by linarith only [d.lo]) d.hi
  have u := (d.residual.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  exact (d.inverse_bound ha (d.residual x)).trans (by linarith only [u])

theorem s_bound (ha : 1/4 ≤ d.a) (x : V4) : ‖d.sProj x‖ ≤ 17*‖x‖ := by
  exact (norm_sub_le (top x) (d.uProj x)).trans
    (by linarith only [top_bound x,d.u_bound ha x])

theorem u_stable (x : V2) : d.uProj (d.incl x) = 0 := by
  change d.deltaInv (boundary _ _ _ (includePlane _ _ _ x)) = 0
  rw [boundary_zero,map_zero]

theorem u_unstable (ha : 1/4 ≤ d.a) (x : V2) :
    d.uProj (d.opposite.incl x) = x := by
  rw [uProj,ContinuousLinearMap.comp_apply,d.cross,d.cancel ha]

theorem s_stable (x : V2) : d.sProj (d.incl x) = x := by
  rw [sProj,sub_apply,d.u_stable,sub_zero]
  exact top_incl _ _ _ _

theorem s_unstable (ha : 1/4 ≤ d.a) (x : V2) :
    d.sProj (d.opposite.incl x) = 0 := by
  rw [sProj,sub_apply,d.u_unstable ha,sub_eq_zero]
  exact top_incl _ _ _ _

theorem decomposition (ha : 1/4 ≤ d.a) (x : V4) :
    d.incl (d.sProj x) + d.opposite.incl (d.uProj x) = x := by
  have h : d.residual (x-d.opposite.incl (d.uProj x)) = 0 := by
    rw [map_sub, d.cross, uProj, ContinuousLinearMap.comp_apply, d.cancel' ha, sub_self]
  have e := split_eq h
  rw [map_sub (f := top),show top (d.opposite.incl (d.uProj x)) = d.uProj x from
    top_incl _ _ _ _] at e
  exact eq_sub_iff_add_eq.mp e

def flow (t : ℝ) := d.evolve d.sProj t + d.opposite.evolve d.uProj t

theorem flow_app (t : ℝ) (x : V4) :
    d.flow t x =
      d.incl (d.wave t (d.sProj x))+d.opposite.incl (d.opposite.wave t (d.uProj x)) := rfl

theorem flow_stable (t : ℝ) (x : V2) :
    d.flow t (d.incl x) = d.incl (d.wave t x) := by
  rw [flow_app,d.s_stable,d.u_stable,map_zero,map_zero,add_zero]

theorem flow_unstable (ha : 1/4 ≤ d.a) (t : ℝ) (x : V2) :
    d.flow t (d.opposite.incl x) = d.opposite.incl (d.opposite.wave t x) := by
  rw [flow_app,d.s_unstable ha,d.u_unstable ha,map_zero,map_zero,zero_add]

theorem flow_group (ha : 1/4 ≤ d.a) (t s : ℝ) (x : V4) :
    d.flow t (d.flow s x) = d.flow (t+s) x := by
  rw [flow_app d s, map_add, flow_stable, flow_unstable d ha,
    wave_group,wave_group,flow_app]

theorem flow_deriv (t : ℝ) :
    HasDerivAt d.flow ((linear d.w).comp (d.flow t)) t := by
  apply ((d.evolve_deriv d.sProj t).add (d.opposite.evolve_deriv d.uProj t)).congr_deriv
  apply ContinuousLinearMap.ext
  intro x
  simp only [flow,add_apply,ContinuousLinearMap.comp_apply,map_add]
  rfl

theorem plane_bound {x : V4} {y : V2} {t z : ℝ}
    (hy : ‖y‖ ≤ 17*‖x‖) (ht : -d.a*t ≤ z) :
    ‖d.incl (d.wave t y)‖ ≤ 400*Real.exp z*‖x‖ := by
  apply (d.incl_le _).trans
  have h := (d.wave_bound t y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by norm_num : (0:ℝ) ≤ 4))
      hy (norm_nonneg _) (by positivity))
  linarith only [h,mul_nonneg (Real.exp_pos z).le (norm_nonneg x)]

def linearData (ha : 1/4 ≤ d.a) : LinearData V4 where
  A := linear d.w
  S := d.incl.comp d.sProj
  U := d.opposite.incl.comp d.uProj
  D := d.flow
  split := d.decomposition ha
  zero := by
    intro x
    rw [flow_app,wave_zero,wave_zero,d.decomposition ha]
  group := d.flow_group ha
  deriv := d.flow_deriv
  orth := by
    intro s x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        d.flow_unstable ha,d.s_unstable ha,map_zero]
  stable := by
    intro t ht x
    rw [ContinuousLinearMap.comp_apply,flow_stable]
    apply d.plane_bound (d.s_bound ha x)
    nlinarith only [ha,ht]
  unstable := by
    intro t ht x
    rw [ContinuousLinearMap.comp_apply,d.flow_unstable ha]
    apply d.opposite.plane_bound (show ‖d.uProj x‖ ≤ 17*‖x‖ by
      linarith only [d.u_bound ha x,norm_nonneg x])
    change -(-d.a)*(-t) ≤ -t/4
    nlinarith only [ha,ht]

theorem stable_of_zero (ha : 1/4 ≤ d.a) (x : V4) (h : d.residual x = 0) :
    (d.linearData ha).S x = x := by
  have e := d.decomposition ha x
  have z : d.uProj x = 0 := by rw [uProj,ContinuousLinearMap.comp_apply,h,map_zero]
  rw [z,map_zero,add_zero] at e
  exact e
end Block
end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.Block.linearData
