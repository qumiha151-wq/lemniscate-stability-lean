import Migration.Focus.Parity
import Migration.Focus.Heat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-! Four nodes, three traces, and the exact negative index on periodic C¹ tests. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

structure Jet (h y : ℝ → ℝ) : Prop where
  d : ∀ x, HasDerivAt h (y x) x
  cy : Continuous y
  ph : Function.Periodic h T

theorem Jet.ch {h y : ℝ → ℝ} (j : Jet h y) : Continuous h :=
  continuous_iff_continuousAt.mpr fun _ => (j.d _).continuousAt

namespace Oval
variable (E : Oval) {h y : ℝ → ℝ}

def form (h y : ℝ → ℝ) := mean (fun x => y x^2-E.Q x*h x^2)
def edgeTerm (h : ℝ → ℝ) (x : ℝ) := h x^2*E.B₁ x/E.B x

theorem node_simple {x : ℝ} (z : E.B x=0) : E.B₁ x≠0 := by
  intro e
  have m := E.wr x
  rw [z,e,zero_mul,mul_zero] at m;linarith [E.positive]

/-- At a simple node the quotient in the boundary term extends
differentiably by zero, even for a test function which is only C¹. -/
theorem edge_node (j : Jet h y) {x : ℝ} (z : E.B x=0) (k : h x=0) :
    HasDerivAt (E.edgeTerm h) (y x^2) x := by
  have n := E.node_simple z
  have a := (j.d x).tendsto_slope
  have b := (E.dB x).tendsto_slope
  have m : Tendsto E.B₁ (𝓝[≠] x) (𝓝 (E.B₁ x)) :=
    E.contB₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t := ((a.pow 2).mul m).div b n
  rw [mul_div_cancel_right₀ _ n] at t
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply t.congr'
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have v : r-x≠0 := sub_ne_zero.mpr hr
  simp only [Pi.div_apply,slope_def_field,k,z,sub_zero,edgeTerm,
    div_zero]
  by_cases w : E.B r=0
  · simp [w]
  field_simp

theorem edge_off (j : Jet h y) {x : ℝ} (z : E.B x ≠ 0) :
    HasDerivAt (E.edgeTerm h)
      (y x^2-E.Q x*h x^2-(y x-h x*E.B₁ x/E.B x)^2) x := by
  apply ((((j.d x).pow 2).mul (E.dB₁ x)).div (E.dB x) z).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem picone (j : Jet h y) (z : ∀ x, E.B x=0 → h x=0) : 0 ≤ E.form h y := by
  let l := fun t => y t^2-E.Q t*h t^2
  let g := fun x => primitive l x-E.edgeTerm h x
  have c : Continuous l := (j.cy.pow 2).sub (E.contQ.mul (j.ch.pow 2))
  have h' (x : ℝ) : ∃ b, 0 ≤ b ∧ HasDerivAt g b x := by
    by_cases k : E.B x=0
    · refine ⟨0,le_rfl,?_⟩
      apply ((prim_d c x).sub (E.edge_node j k (z x k))).congr_deriv
      simp [l,z x k]
    refine ⟨_,sq_nonneg (y x-h x*E.B₁ x/E.B x),?_⟩
    apply ((prim_d c x).sub (E.edge_off j k)).congr_deriv
    unfold l;ring
  have a := monotone_of_deriv_nonneg (f:=g)
    (fun x => (h' x).choose_spec.2.differentiableAt) (fun x => by
      rw [(h' x).choose_spec.2.deriv]; exact (h' x).choose_spec.1)
  have b := a tpos.le
  have p : Function.Periodic (E.edgeTerm h) T :=
    fun x => by simp only [edgeTerm,j.ph x,E.perB₁ x,E.perB x]
  have d : E.edgeTerm h T=E.edgeTerm h 0 := by simpa only [zero_add] using p 0
  simp only [g,primitive,intervalIntegral.integral_same,d] at b
  exact div_nonneg (by change 0 ≤ ∫ t in (0:ℝ)..T,l t;linarith) tpos.le
end Oval

end

section

open Real
namespace Oval
variable (E : Oval) {h y : ℝ → ℝ}

theorem zero_B {x : ℝ} (z : E.B x=0) : sin (2*x)=0 := by
  have a := E.ha.ne'
  have b := E.hb.ne'
  have d := E.nz x
  rw [B,S,X₀,Y₀,X,Y] at z
  rw [sin_two_mul]
  field_simp at z
  apply mul_left_cancel₀ (mul_ne_zero a b)
  linarith

theorem four_nodes (p : Function.Periodic h T)
    (a : h 0=0) (b : h (π/2)=0) (c : h π=0) (d : h (3*π/2)=0) :
    ∀ x, E.B x=0 → h x=0 := by
  intro x v
  obtain ⟨n,k⟩ := sin_eq_zero_iff.mp (E.zero_B v)
  have m : ((n%4:ℤ):ℝ)+4*((n/4:ℤ):ℝ)=(n:ℝ) := by exact_mod_cast Int.emod_add_mul_ediv n 4
  have e : x=((n%4:ℤ):ℝ)*π/2+((n/4:ℤ):ℝ)*T := by
    unfold T
    linear_combination -k/2 - π/2*m
  rw [e,p.int_mul (n/4)]
  have i : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases i with r|r|r|r
  · simpa [r] using a
  · simpa [r] using b
  · rw [r];norm_num;exact c
  · rw [r];norm_num;exact d

theorem A_zero : E.A 0≠0 := by
  have z : E.B 0=0 := by simp [B,S,Y₀,Y]
  intro q
  have r := E.wr 0
  rw [q,z,zero_mul,zero_mul] at r;linarith [E.positive]

theorem form_move (j : Jet h y) (c : ℝ) :
    E.form (fun t => h t-c*E.A t) (fun t => y t-c*E.A₁ t)=E.form h y := by
  let u := fun t => (c^2*E.A t-2*c*h t)*E.A₁ t
  let f := fun t => (y t-c*E.A₁ t)^2-E.Q t*(h t-c*E.A t)^2
  let g := fun t => y t^2-E.Q t*h t^2
  have p : Function.Periodic u T :=
    fun t => by simp only [u,E.perA t,E.perA₁ t,j.ph t]
  have d (x : ℝ) : HasDerivAt u (f x-g x) x := by
    apply ((((E.dA x).const_mul (c^2)).sub ((j.d x).const_mul (2*c))).mul
      (E.dA₁ x)).congr_deriv
    simp only [Pi.sub_apply,f,g];ring
  have a := E.contA
  have b := E.contA₁
  have q := E.contQ
  have i := j.ch
  have l := j.cy
  have cf : Continuous f := by unfold f;fun_prop
  have cg : Continuous g := by unfold g;fun_prop
  have r := mean_deriv_zero p d (cf.sub cg)
  rw [mean_sub cf cg,sub_eq_zero] at r
  exact r

theorem node_bound (j : Jet h y)
    (b : h (π/2)=h 0/E.A 0*E.A (π/2))
    (c : h π=h 0/E.A 0*E.A π) (d : h (3*π/2)=h 0/E.A 0*E.A (3*π/2)) : 0 ≤ E.form h y := by
  let a := h 0/E.A 0
  have v : Jet (fun t => h t-a*E.A t) (fun t => y t-a*E.A₁ t) :=
    ⟨fun t => (j.d t).sub ((E.dA t).const_mul a),j.cy.sub (continuous_const.mul E.contA₁),
      fun t => by simp only [j.ph t,E.perA t]⟩
  rw [←E.form_move j a]
  apply E.picone v
  apply E.four_nodes v.ph
  · dsimp only [a]; rw [div_mul_cancel₀ _ E.A_zero,sub_self]
  · exact sub_eq_zero.mpr b
  · exact sub_eq_zero.mpr c
  · exact sub_eq_zero.mpr d
end Oval

end

section

open Real
namespace Oval
variable (E : Oval)
def harmonic (u v x : ℝ) := u*cos x+v*sin x
def harmonic₁ (u v x : ℝ) := -u*sin x+v*cos x
def test (c u v x : ℝ) := c*E.D x+harmonic u v x
def test₁ (c u v x : ℝ) := c*E.D₁ x+harmonic₁ u v x
theorem harmonic_d (u v x : ℝ) :
    HasDerivAt (harmonic u v) (harmonic₁ u v x) x := by
  apply (((hasDerivAt_cos x).const_mul u).add ((hasDerivAt_sin x).const_mul v)).congr_deriv
  unfold harmonic₁;ring
theorem harmonic_dd (u v x : ℝ) :
    HasDerivAt (harmonic₁ u v) (-harmonic u v x) x := by
  apply (((hasDerivAt_sin x).const_mul (-u)).add ((hasDerivAt_cos x).const_mul v)).congr_deriv
  unfold harmonic;ring

theorem test_jet (c u v : ℝ) : Jet (E.test c u v) (E.test₁ c u v) := by
  refine ⟨fun x => ((E.dD x).const_mul c).add (harmonic_d u v x),?_,?_⟩
  · have a : Continuous E.D₁ := continuous_iff_continuousAt.mpr fun _ => (E.ddD _).continuousAt
    unfold test₁ harmonic₁;fun_prop
  intro x; simp only [test,harmonic,E.perD x,T,cos_add_two_pi,sin_add_two_pi]

theorem test_identity (c u v : ℝ) :
    E.form (E.test c u v) (E.test₁ c u v) =
      -(4*mass (fun x => c*E.r x*E.D x)+3*mass (fun x => E.r x*harmonic u v x)) := by
  let i := E.test c u v
  let j := E.test₁ c u v
  let f := fun x => c*E.r x*E.D x
  let g := fun x => E.r x*harmonic u v x
  let l := fun x => j x^2-E.Q x*i x^2
  have s : Jet i j := E.test_jet c u v
  have w : Function.Periodic (fun x => i x*j x) T :=
    fun x => by simp only [s.ph x,per_derivative s.d s.ph x]
  have d (x : ℝ) : HasDerivAt (fun z => i z*j z)
      (l x+4*f x^2+3*g x^2+7*(f x*g x)) x := by
    have b := ((E.ddD x).const_mul c).add (harmonic_dd u v x)
    apply ((s.d x).mul b).congr_deriv
    simp only [l,i,j,f,g,test,test₁,Q,Pi.add_apply];ring
  have r := E.contR
  have m := E.contD
  have a : Continuous f := by unfold f;fun_prop
  have b : Continuous g := by unfold g harmonic;fun_prop
  have n : Continuous l := (s.cy.pow 2).sub (E.contQ.mul (s.ch.pow 2))
  have h : Continuous (fun t => 4*f t^2) := by fun_prop
  have k : Continuous (fun t => 3*g t^2) := by fun_prop
  have y : Continuous (fun t => 7*(f t*g t)) := by fun_prop
  have e : Continuous (fun t => l t+4*f t^2) := n.add h
  have o : Continuous (fun t => l t+4*f t^2+3*g t^2) := e.add k
  have p : Function.Antiperiodic (fun t => f t*g t) π := by
    intro t; simp only [f,g,Oval.r,harmonic,E.halfD _,sin_add_pi,cos_add_pi];ring
  have q := mean_deriv_zero w d (o.add y)
  rw [mean_add o y,mean_add e k,mean_add n h,mean_scale,mean_scale,mean_scale,anti_mean p] at q
  change mean l= -(4*mass f+3*mass g)
  unfold mass;linarith

theorem test_strict (c u v : ℝ) (z : c≠0 ∨ u≠0 ∨ v≠0) :
    E.form (E.test c u v) (E.test₁ c u v)<0 := by
  rw [E.test_identity]
  have p (x : ℝ) : E.r x≠0 := div_ne_zero E.positive.ne' (pow_ne_zero 2 (E.nz x))
  let f := fun x => c*E.r x*E.D x
  let g := fun x => E.r x*harmonic u v x
  have a : Continuous f := (continuous_const.mul E.contR).mul E.contD
  have b : Continuous g := E.contR.mul (continuous_iff_continuousAt.mpr fun _ =>
    (harmonic_d _ _ _).continuousAt)
  have q : Function.Periodic f T := fun t => by simp only [f,E.perD t,E.perR t]
  have k : Function.Periodic g T :=
    fun t => by simp only [g,E.perR t,harmonic,T,sin_add_two_pi,cos_add_two_pi]
  change -(4*mass f+3*mass g)<0
  rcases z with d|d
  · have t : 0<mass f := mean_sq_pos a q (x:=0) (mul_ne_zero
      (mul_ne_zero d (p 0)) (E.nz 0))
    linarith [mass_nn g]
  have i : ∃ x, g x≠0 := by
    rcases d with z|z
    · exact ⟨0,mul_ne_zero (p _) (by simp [harmonic,z])⟩
    exact ⟨π/2,mul_ne_zero (p _) (by simp [harmonic,z])⟩
  obtain ⟨x,w⟩ := i
  have t : 0<mass g := mean_sq_pos b k w
  linarith [mass_nn f]
end Oval

end

section

open Real
namespace Oval
variable (E : Oval)

/-- Dimension n is admissible if there is a linear family of periodic C¹
functions on which the energy is strictly negative off the origin. -/
def negative (n : ℕ) : Prop :=
  ∃ L : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ v, ∃ y, Jet (L v) y ∧ (v≠0 → E.form (L v) y<0)

def fraction (h : ℝ → ℝ) (t : ℝ) := h t-h 0/E.A 0*E.A t

def trace : (ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun h := (E.fraction h (π/2),E.fraction h π,E.fraction h (3*π/2))
  map_add' := by
    intro h g
    simp only [fraction,Pi.add_apply,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  map_smul' := by
    intro c h
    simp only [fraction,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Prod.smul_mk,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

theorem index_upper {n : ℕ} (d : E.negative n) : n≤3 := by
  obtain ⟨L,p⟩ := d
  let R := E.trace.comp L
  have w : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v z
    by_contra h
    obtain ⟨y,j,k⟩ := p v
    change (E.fraction (L v) (π/2),E.fraction (L v) π,E.fraction (L v) (3*π/2))=
      ((0:ℝ),0,0) at z
    simp only [Prod.mk.injEq,fraction,sub_eq_zero] at z
    exact (k h).not_ge (E.node_bound j z.1 z.2.1 z.2.2)
  have h := LinearMap.finrank_le_finrank_of_injective w
  simpa only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,Module.finrank_self] using h

def testSpace : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun v := E.test (v 0) (v 1) (v 2)
  map_add' := by
    intro v w;funext t;simp only [test,harmonic,Pi.add_apply];ring
  map_smul' := by
    intro c v;funext t
    simp only [test,harmonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem index_lower : E.negative 3 := by
  refine ⟨E.testSpace,fun v => ⟨_,E.test_jet (v 0) (v 1) (v 2),?_⟩⟩
  intro u
  apply E.test_strict
  by_contra! a
  apply u
  funext i
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2

/-- The negative index of -∂²-Q is three, irrespective of eccentricity. -/
theorem normal_index : IsGreatest {n : ℕ | E.negative n} 3 :=
  ⟨E.index_lower,fun _ h => E.index_upper h⟩
end Oval

end

end MigrationGeometry.Focus
