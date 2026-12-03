import LengthGrowth.ActualFlow.SharpVirial
import LengthGrowth.ActualFlow.PhysicalSaturationGap
import LengthGrowth.ActualFlow.GrowthEquivalence
import LengthGrowth.ActualFlow.NormalizedProduct

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LengthGrowth.ClosedFrenetCurve

variable (c : ClosedFrenetCurve)

/-- Normal component of the generator of a planar similarity. -/
def simNormal (p z : ℂ) (u : ℝ) := inner ℝ (c.normal u) (p+z*c.curve u)

theorem simNormal_continuous (p z : ℂ) : Continuous (c.simNormal p z) := by
  have hn := continuous_iff_continuousAt.mpr fun u => (c.normal_deriv u).continuousAt
  have hc := continuous_iff_continuousAt.mpr fun u => (c.curve_deriv u).continuousAt
  exact hn.inner (continuous_const.add (continuous_const.mul hc))

private theorem stress_spin (z : ℂ) (u : ℝ) :
    inner ℝ (c.stress u) (z*c.tangent u)=z.re*(c.curvature u)^2/2+z.im*c.curvature₁ u := by
  change (z*c.tangent u*star (c.stress u)).re=_
  rw [mul_assoc,c.tangent_mul_star_stress]
  simp [Complex.mul_re, ←Complex.ofReal_pow]
  ring

theorem force_simNormal (p z : ℂ) :
    (∫u in 0..c.period,c.force u*c.simNormal p z u) = -z.re*c.energy := by
  let f := fun u=>c.force u*c.simNormal p z u
  let g := fun u=>z.re*((c.curvature u)^2/2)
  let B := fun u=>inner ℝ (c.stress u) (p+z*c.curve u)-z.im*c.curvature u
  have db (u) : HasDerivAt B (f u+g u) u := by
    apply (((c.stress_deriv u).inner ℝ (((c.curve_deriv u).const_mul z).const_add p)).sub
      ((c.curvature_deriv u).const_mul z.im)).congr_deriv
    rw [←Complex.real_smul,real_inner_smul_left,c.stress_spin]
    dsimp only [f,g,simNormal]
    ring
  have cf : Continuous f := c.force_continuous.mul (c.simNormal_continuous ..)
  have cg : Continuous g := continuous_const.mul ((c.curvature_continuous.pow 2).div_const 2)
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun u _=>db u) ((cf.add cg).intervalIntegrable ..)
  have bp : B c.period=B 0 := by
    dsimp only [B]
    rw [show c.stress c.period=c.stress 0 by simpa using c.stress_periodic 0,
        show c.curve c.period=c.curve 0 by simpa using c.curve_periodic 0,
        show c.curvature c.period=c.curvature 0 by simpa using c.curvature_periodic 0]
  rw [bp,sub_self,intervalIntegral.integral_add (cf.intervalIntegrable ..) (cg.intervalIntegrable ..)] at eqn
  dsimp only [g] at eqn
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div] at eqn
  change (∫u in 0..c.period,f u) = -z.re*((∫u in 0..c.period,c.curvature u^2)/2)
  linarith only [eqn]

theorem curvature_simNormal (p z : ℂ) :
    (∫u in 0..c.period,c.curvature u*c.simNormal p z u) = -z.re*c.period := by
  let B := fun u=>inner ℝ (c.tangent u) (p+z*c.curve u)
  let f := fun u=>c.curvature u*c.simNormal p z u
  have d (u) : HasDerivAt B (f u+z.re) u := by
    apply ((c.tangent_deriv u).inner ℝ (((c.curve_deriv u).const_mul z).const_add p)).congr_deriv
    have hu : c.tangent u*star (c.tangent u)=1 := by
      rw [show star (c.tangent u)=conj (c.tangent u) by rfl,Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq,c.tangent_unit]
    have t : inner ℝ (c.tangent u) (z*c.tangent u)=z.re := by
      change (z*c.tangent u*star (c.tangent u)).re=_
      rw [mul_assoc,hu,mul_one]
    rw [←Complex.real_smul,real_inner_smul_left,t]
    exact add_comm .. 
  have cf : Continuous f := c.curvature_continuous.mul (c.simNormal_continuous ..)
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun u _=>d u) ((cf.add continuous_const).intervalIntegrable ..)
  have bp : B c.period=B 0 := by
    dsimp only [B]
    rw [show c.tangent c.period=c.tangent 0 by simpa using c.tangent_periodic 0,
        show c.curve c.period=c.curve 0 by simpa using c.curve_periodic 0]
  rw [bp,sub_self,intervalIntegral.integral_add (f:=f) (g:=fun _=>z.re) (cf.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at eqn
  change (∫u in 0..c.period,f u) = -z.re*c.period
  linarith only [eqn]

def simInertia (p z : ℂ) := ∫u in 0..c.period,(c.simNormal p z u)^2

theorem simInertia_pos (p z : ℂ) (hz : z.re=1) : 0<c.simInertia p z := by
  have h:=interval_integral_mul_sq_le c.curvature_continuous (c.simNormal_continuous p z) c.period_pos.le
  rw [c.curvature_simNormal,hz,neg_one_mul,neg_sq] at h
  have pos:=sq_pos_of_pos c.period_pos
  have nonneg:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) c.period_pos.le (fun u=>sq_nonneg (c.curvature u))
  by_contra! hn
  exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos nonneg hn))) pos

private theorem projected_pairing {f g q : ℝ→ℝ} (l a b : ℝ)
    (cf : Continuous f) (cg : Continuous g) (cq : Continuous q) :
    (∫u in 0..l,(f u+a*q u)*(g u+b*q u)) =
      (∫u in 0..l,f u*g u)+b*(∫u in 0..l,f u*q u)+a*(∫u in 0..l,g u*q u)+
      (a*b)*(∫u in 0..l,(q u)^2) := by
  have h₀ := cf.mul cg
  have h₁ : Continuous (fun u=>b*(f u*q u)) := continuous_const.mul (cf.mul cq)
  have h₂ : Continuous (fun u=>a*(g u*q u)) := continuous_const.mul (cg.mul cq)
  have h₃ : Continuous (fun u=>(a*b)*(q u)^2) := continuous_const.mul (cq.pow 2)
  calc _ = ∫u in (0:ℝ)..l,f u*g u+b*(f u*q u)+a*(g u*q u)+(a*b)*(q u)^2 := by
            apply intervalIntegral.integral_congr
            intro u _
            ring
       _ = _ := by
            rw [intervalIntegral.integral_add (f:=fun u=>f u*g u+b*(f u*q u)+a*(g u*q u))
              (((h₀.add h₁).add h₂).intervalIntegrable ..) (h₃.intervalIntegrable ..),
              intervalIntegral.integral_add (f:=fun u=>f u*g u+b*(f u*q u))
              ((h₀.add h₁).intervalIntegrable ..) (h₂.intervalIntegrable ..),
              intervalIntegral.integral_add (f:=fun u=>f u*g u) (h₀.intervalIntegrable ..) (h₁.intervalIntegrable ..)]
            simp only [intervalIntegral.integral_const_mul]

/-- Sharp covariance inequality after removing the common normal support
component of both force and curvature. The normal component includes any
translation and rotation in addition to unit dilation. -/
theorem projected_force_covariance (p z : ℂ) (hz : z.re=1) :
    ((∫u in 0..c.period,c.curvature u*c.force u)-c.period*c.energy/c.simInertia p z)^2 ≤
      (2*c.energy-c.period^2/c.simInertia p z)*(c.dissipation-c.energy^2/c.simInertia p z) := by
  let I:=c.simInertia p z
  let q:=c.simNormal p z
  let k:=c.curvature
  let f:=c.force
  let E:=c.energy
  let L:=c.period
  have hn : I≠0 := (c.simInertia_pos p z hz).ne'
  have hk : Continuous k := c.curvature_continuous
  have hf : Continuous f := c.force_continuous
  have hq : Continuous q := c.simNormal_continuous p z
  have h:=interval_integral_mul_sq_le (f:=fun u=>k u+(L/I)*q u) (g:=fun u=>f u+(E/I)*q u)
    (hk.add (continuous_const.mul hq)) (hf.add (continuous_const.mul hq)) c.period_pos.le
  have kq : (∫u in (0:ℝ)..L,k u*q u)= -L := by simpa [hz,L,q,k] using c.curvature_simNormal p z
  have fq : (∫u in (0:ℝ)..L,f u*q u)= -E := by simpa [hz,L,E,q,f] using c.force_simNormal p z
  have qq : (∫u in (0:ℝ)..L,q u^2)=I := rfl
  have kk : (∫u in (0:ℝ)..L,k u*k u)=2*E := by
    dsimp [L,k,E,energy]
    simp only [←sq]
    ring
  have ff : (∫u in (0:ℝ)..L,f u*f u)=c.dissipation := by simp only [←sq]; rfl
  have kkc (u) : (k u+L/I*q u)^2=(k u+L/I*q u)*(k u+L/I*q u) := sq ..
  have ffc (u) : (f u+E/I*q u)^2=(f u+E/I*q u)*(f u+E/I*q u) := sq ..
  change (∫u in (0:ℝ)..L,(k u+(L/I)*q u)*(f u+(E/I)*q u))^2 ≤
    (∫u in (0:ℝ)..L,(k u+(L/I)*q u)^2)*(∫u in (0:ℝ)..L,(f u+(E/I)*q u)^2) at h
  simp only [kkc,ffc,projected_pairing L _ _ hk hf hq,projected_pairing L _ _ hk hk hq,
    projected_pairing L _ _ hf hf hq,kk,ff,qq,kq,fq] at h
  change ((∫u in (0:ℝ)..L,k u*f u)-L*E/I)^2 ≤ (2*E-L^2/I)*(c.dissipation-E^2/I)
  convert h using 1 <;> field_simp <;> ring

end LengthGrowth.ClosedFrenetCurve

namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

def similarityRate (t I : ℝ) :=
  c.energy t*Real.sqrt ((2*c.energy t-(c.length t)^2/I)*(c.dissipation t-(c.energy t)^2/I))-
    c.length t*(c.dissipation t-(c.energy t)^2/I)

theorem product_rate_le_similarityRate {t : ℝ} (ht : 0≤t) (p z : ℂ) (hz : z.re=1) :
    c.energy t*c.lengthRate t-c.length t*c.dissipation t ≤
      c.similarityRate t ((c.regularPositionAt ht).closedFrenetCurve.simInertia p z) := by
  let g:=c.regularPositionAt ht
  let a:=g.closedFrenetCurve
  have h:=a.projected_force_covariance p z hz
  have he : a.energy=c.energy t := g.closedFrenetCurve_energy
  have hd : a.dissipation=c.dissipation t := g.closedFrenetCurve_dissipation
  have hl : a.period=c.length t := rfl
  have hj : (∫u in 0..a.period,a.curvature u*a.force u)=c.lengthRate t :=
    g.arclength_integral_curvature_force
  rw [hj,he,hd,hl] at h
  have q:=mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h) (c.energy_pos ht).le
  change _ ≤ c.energy t*Real.sqrt ((2*c.energy t-(c.length t)^2/a.simInertia p z)*
    (c.dissipation t-(c.energy t)^2/a.simInertia p z))-c.length t*(c.dissipation t-(c.energy t)^2/a.simInertia p z)
  simp only [div_eq_mul_inv] at q ⊢
  linarith only [q]

/-- The similarity generator may be chosen independently at each time.
A bounded primitive majorizing the logarithmic growth cost suffices. -/
theorem quarter_length_of_similarity_action (hf : c.IsNormalFEF)
    (A g : ℝ→ℝ) (cap : ℝ) (cont : ContinuousOn A (Ici 0))
    (bounded : ∀t,0≤t→A t≤cap) (dA : ∀t,0<t→HasDerivAt A (g t) t)
    (env : ∀t (ht : 0<t),∃p z : ℂ,z.re=1 ∧
      c.similarityRate t ((c.regularPositionAt ht.le).closedFrenetCurve.simInertia p z) ≤
      c.normalizedProduct t*g t) : c.HasQuarterLengthBound := by
  let f:=fun t=>Real.log (c.normalizedProduct t)-A t
  have pos (t : ℝ) (ht : 0≤t) : 0<c.normalizedProduct t := mul_pos (c.energy_pos ht) (c.length_pos ht)
  have cf : ContinuousOn f (Ici 0) :=
    (c.normalizedProduct_continuousOn.log (fun t ht=>(pos t ht).ne')).sub cont
  have df (t : ℝ) (ht : 0<t) : HasDerivAt f
      ((c.energy t*c.lengthRate t-c.length t*c.dissipation t)/c.normalizedProduct t-g t) t :=
    ((c.normalizedProduct_hasDerivAt_normal hf ht).log (pos t ht.le).ne').sub (dA t ht)
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) cf
    · rw [interior_Ici]
      intro t ht
      exact (df t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨p,z,hz,h⟩:=env t ht
      rw [(df t ht).deriv]
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (pos t ht.le)).2
      simpa only [mul_comm (g t)] using (c.product_rate_le_similarityRate ht.le p z hz).trans h
  apply (c.quarter_length_iff_bounded_energyLength hf).2
  refine ⟨Real.exp (Real.log (c.normalizedProduct 0)-A 0+cap),?_⟩
  intro t ht
  have h:=hm (show (0:ℝ)∈Ici 0 by simp) (mem_Ici.mpr ht) ht
  change Real.log (c.normalizedProduct t)-A t ≤ Real.log (c.normalizedProduct 0)-A 0 at h
  have y : Real.log (c.normalizedProduct t)≤Real.log (c.normalizedProduct 0)-A 0+cap := by
    linarith only [h,bounded t ht]
  change c.normalizedProduct t ≤ _
  simpa only [Real.exp_log (pos t ht)] using Real.exp_le_exp.mpr y

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ClosedFrenetCurve.force_simNormal
#print axioms LengthGrowth.ClosedFrenetCurve.curvature_simNormal
#print axioms LengthGrowth.ClosedFrenetCurve.projected_force_covariance
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_similarity_action
