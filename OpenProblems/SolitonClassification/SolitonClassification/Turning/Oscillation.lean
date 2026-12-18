import SolitonClassification.Turning.Closure

/-! # Oscillation and comparison angles -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem primitive {f g : ℝ → ℝ} {a b : ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) :
    (∫ t in a..b,g t)=f b-f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _)

theorem av_primitive {f g : ℝ → ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) :
    tau * av g=f tau-f 0 := by rw [←av_def,primitive d c]

theorem weighted_mean {f g : ℝ → ℝ} (pf : Function.Periodic f tau)
    (d : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g) (h : av f = 0) (s : ℝ) :
    av (fun t => (t-tau/2)*g (t+s))=f s := by
  have c := cont d
  let F (t : ℝ) := (t-tau/2)*f (t+s)
  let G (t : ℝ) := f (t+s)+(t-tau/2)*g (t+s)
  have a (t : ℝ) : HasDerivAt F (G t) t := by
    have r := hasDerivAt_id' t
    apply ((r.sub_const (tau/2)).mul ((d (t+s)).comp t (r.add_const s))).congr_deriv
    unfold G; simp only [Function.comp_apply]; ring
  have i := av_primitive a (by unfold G;fun_prop)
  unfold G F at i
  rw [av_add (by fun_prop) (by fun_prop),av_shift pf s,h,zero_add,zero_add,
    add_comm tau s,pf s] at i
  apply mul_left_cancel₀ tp.ne'
  linarith only [i]

theorem kernel_rms : rms (fun t => t-tau/2) ≤ 1.82 := by
  let F (t : ℝ) := (t-tau/2)^3/3
  have d (t : ℝ) : HasDerivAt F ((t-tau/2)^2) t := by
    apply ((((hasDerivAt_id' t).sub_const (tau/2)).pow 3).div_const 3).congr_deriv
    norm_num
  have i := av_primitive (g:=fun t => (t-tau/2)^2) d (by fun_prop)
  unfold F at i
  have e : av (fun t => (t-tau/2)^2) = tau^2/12 := by
    apply mul_left_cancel₀ tp.ne';linarith only [i]
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq,e]
  linarith only [pow_le_pow_left₀ tp.le tu 2]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem rms_shift {g : ℝ → ℝ} (p : Function.Periodic g tau) (s : ℝ) :
    rms (fun t => g (t+s)) = rms g := by
  have e : Function.Periodic (fun t => g t^2) tau := p.comp (fun x => x^2)
  unfold rms; rw [av_shift e s]

theorem raw_shift {g : ℝ → ℝ} (p : Function.Periodic g tau) (s : ℝ) :
    raw (fun t => g (t+s)) = raw g := by
  apply (sq_eq_sq₀ (un _) (un _)).mp
  rw [rscale,rscale,rms_shift p s]

theorem period_d {f g : ℝ → ℝ} (p : Function.Periodic f tau)
    (d : ∀ t, HasDerivAt f (g t) t) : Function.Periodic g tau := by
  intro t
  have e := (d (t+tau)).comp t ((hasDerivAt_id' t).add_const tau)
  have i : (f ∘ (fun x => x+tau))=f := funext p
  rw [i,mul_one] at e
  exact e.unique (d t)

theorem oscillation {f g : ℝ → ℝ} (z : Axial f g) (s : ℝ) :
    |f s| ≤ 1.82 * rms g := by
  have p := period_d z.pf z.df
  have c := z.cg
  have j := r_cs (f:=fun t => t-tau/2) (g:=fun t => g (t+s)) (by fun_prop) (by fun_prop)
  rw [weighted_mean z.pf z.df c z.mean,rms_shift p] at j
  exact j.trans (mul_le_mul_of_nonneg_right kernel_rms (rn _))

theorem Axial.sub {θ k ψ K : ℝ → ℝ} (z : Axial θ k) (q : Axial ψ K) :
    Axial (fun t => θ t-ψ t) (fun t => k t-K t) := by
  refine ⟨z.pf.sub q.pf,fun t => (z.df t).sub (q.df t),z.cg.fun_sub q.cg,?_,?_⟩
  · rw [av_sub z.cf q.cf,z.mean,q.mean,sub_zero]
  · have p := z.cf
    have r := q.cf
    simp only [sub_mul]
    rw [av_sub (by fun_prop) (by fun_prop),z.phase,q.phase,sub_zero]

theorem firstC_sub {θ ψ : ℝ → ℝ} (c : Continuous θ) (q : Continuous ψ) :
    firstC (fun t => θ t-ψ t) = firstC θ-firstC ψ := by
  unfold firstC
  simp only [sub_mul]
  rw [av_sub (by fun_prop) (by fun_prop),mul_sub]

theorem rest_sub {θ ψ : ℝ → ℝ} (c : Continuous θ) (q : Continuous ψ) :
    rest (fun t => θ t-ψ t) = fun t => rest θ t-rest ψ t := by
  funext t
  unfold rest;rw [firstC_sub c q];ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Requirements on a comparison angle. The expression in
`jump` measures the residual for the constrained minimization of
the bending energy, independent of the similarity equation. -/
structure Reference (ψ K J : ℝ → ℝ) : Prop extends Axial ψ K where
  dK : ∀ t, HasDerivAt K (J t) t
  cJ : Continuous J
  principalC : firstC ψ = -2.36974
  tail : rms (rest ψ) ≤ 0.067
  basal : rms K^2 = 2.8481312674
  closure : |av (fun t => cos (ψ t))| ≤ 0.0001
  major : ∀ t, cos (ψ t) ≤ 0.21-0.8*co 2 t
  jump : ∀ t, |J t+2.184*sin (ψ t)| ≤ 0.0055
  remainder : rms (fun t => J t-2.36974*co 1 t) ≤ 0.61
  first_zero : orth (fun t => J t-2.36974*co 1 t) 1
  second_zero : orth (fun t => J t-2.36974*co 1 t) 2

theorem Fixed.seed {θ k ψ K J : ℝ → ℝ} (z : Fixed θ k) (r : Reference ψ K J) :
    rms (fun t => θ t-ψ t)^2 ≤ 0.56 := by
  apply initial_budget z.sign z.secondary (by linarith only [z.cap])
    (by rw [←z.mass_r];exact z.floor) (r_tri (rest_c z.cf) (rest_c r.cf)) r.tail (rn _)
  rw [(z.toAxial.sub r.toAxial).mass_r,rest_sub z.cf r.cf,firstC_sub z.cf r.cf,r.principalC]
  ring

theorem diff_energy {θ k ψ K J : ℝ → ℝ} (z : Axial θ k) (r : Reference ψ K J) :
    rms (fun t => k t-K t)^2 = rms k^2-2.8481312674+
      2*av (fun t => (θ t-ψ t)*J t) := by
  have v := z.sub r.toAxial
  have i := av_parts v.pf (period_d r.pf r.df) v.df r.dK v.cg r.cJ
  have q := r.cg
  have p := z.cg
  simp only [sub_mul] at i
  rw [av_sub (by fun_prop) (by fun_prop),
    show av (fun t => K t*K t) = rms K^2 by rw [rsq];simp only [sq]] at i
  rw [r_sub p q]; simp only [sub_mul]
  linarith only [r.basal,i]

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.weighted_mean
#print axioms ClosedSimilarity.Turning.kernel_rms
#print axioms ClosedSimilarity.Turning.period_d
#print axioms ClosedSimilarity.Turning.oscillation
#print axioms ClosedSimilarity.Turning.Axial.sub
#print axioms ClosedSimilarity.Turning.Fixed.seed
#print axioms ClosedSimilarity.Turning.diff_energy
